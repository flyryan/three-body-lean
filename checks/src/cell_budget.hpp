// Uniform, precomputed rounding and truncation bounds. All templates are
// interval data at coarse cells, independent of any later point query.
namespace cellbudget {

Z eps;
Box widen(const Box &v) { return {v.lo - eps, v.hi + eps}; }
Z magnitude(const Vec &x) { return *std::max_element(x.begin(), x.end()); }
Box ratio(const Box &z, int k) {
    Z den = step_den * (k + 1);
    return {-ceil_div(-z.lo * step_num, den), ceil_div(z.hi * step_num, den)};
}

// Bound all coefficients through order p (=order) in a weighted time
// variable. step_num/step_den is H=rho*h where h is the runtime step.
// eps allows all runtime roundoff at one operation (over all degrees).
bool norm_check(Graph &g, const Boxes &init, Z &largest, Z &sensitivity) {
    std::vector<Boxes> q(g.size(), Boxes(order + 1));
    for (int i = 0; i < dim; ++i)
        q[i][0] = init[i];
    for (int k = 0; k <= order; ++k) {
        for (size_t a = dim; a < g.size(); ++a) {
            const Node &v = g[a];
            Box x;
            if (v.op == 'c')
                x = k ? Box{} : v.c;
            else if (v.op == '+')
                x = q[v.i][k] + q[v.j][k];
            else if (v.op == 's')
                x = widen(q[v.i][k] * v.c);
            else if (v.op == '*') {
                for (int j = 0; j <= k; ++j)
                    x = x + q[v.i][j] * q[v.j][k - j];
                x = widen(x);
            } else
                throw std::runtime_error("unsupported operation");
            q[a][k] = x;
        }
        if (k < order)
            for (int i = 0; i < dim; ++i)
                q[i][k + 1] = widen(ratio(q[out[i]][k], k));
    }
    Vec b(g.size()), u(g.size()), tail(g.size()), cost(g.size());
    for (size_t a = 0; a < g.size(); ++a) {
        const Node &v = g[a];
        for (const Box &z : q[a])
            b[a] += z.magnitude();
        if (b[a] > unit * 1024)
            return false;
        if (v.op == '*') {
            Z x = 0, sum = 0;
            for (int i = 1; i <= order; ++i) {
                sum += q[v.j][order + 1 - i].magnitude();
                addmul(x, q[v.i][i].magnitude(), sum);
            }
            cost[a] = up(x);
        }
    }
    // All time orders > p are tested at once, including the effect of
    // a causal recurrence truncated anywhere past this verification prefix.
    for (int it = 0; it < 80; ++it) {
        for (size_t k = dim; k < g.size(); ++k) {
            const Node &v = g[k];
            int i = v.i, j = v.j;
            if (v.op == '+')
                tail[k] = tail[i] + tail[j];
            if (v.op == 's')
                tail[k] = eps + up(v.c.magnitude() * tail[i]);
            if (v.op == '*')
                tail[k] = eps + cost[k] + up(b[i] * tail[j] + b[j] * tail[i] + tail[i] * tail[j]);
            if (tail[k] > unit * 512)
                return false;
        }
        bool ok = true;
        for (int i = 0; i < dim; ++i) {
            int a = out[i];
            Z r = eps +
                  ceil_div(step_num * (tail[a] + q[a][order].magnitude()), step_den * (order + 1));
            if (r > tail[i]) {
                tail[i] = r + 1 + (r >> 4);
                ok = false;
            }
        }
        if (ok) {
            // Now compare the stored DAG nodes to the exact evaluations at
            // the stored inputs, for the fields on the real unit interval.
            // Input rounding enters at initialization, not in this comparison.
            Vec exact(g.size());
            for (size_t k = 0; k < g.size(); ++k) {
                const Node &v = g[k];
                int i = v.i, j = v.j;
                Z a = b[k] + tail[k];
                if (v.op == 'i' || v.op == 'c')
                    exact[k] = a;
                if (v.op == '+')
                    exact[k] = exact[i] + exact[j];
                if (v.op == 's')
                    exact[k] = up(exact[i] * v.c.magnitude());
                if (v.op == '*')
                    exact[k] = up(exact[i] * exact[j]);
                if (exact[k] > largest)
                    largest = exact[k];
                if (a > largest)
                    largest = a;
                if (v.op == '+')
                    u[k] = u[i] + u[j];
                if (v.op == 's')
                    u[k] = eps + up(v.c.magnitude() * u[i]);
                if (v.op == '*')
                    u[k] =
                        eps + up((b[i] + tail[i]) * u[j] + (b[j] + tail[j]) * u[i] + u[i] * u[j]);
                if (u[k] > unit || a > unit * 2048)
                    return false;
                if (u[k] > sensitivity)
                    sensitivity = u[k];
            }
            return true;
        }
    }
    return false;
}

void run_bounds(Graph &g, int count) {
    if (bits < 96 || step_num <= 0 || dim > 64 || order > 100)
        throw std::runtime_error("budget options");
    eps = unit >> 80;
    int rho;
    if (!(std::cin >> rho) || rho < 2 || rho > 64)
        throw std::runtime_error("bad time weight");
    for (const Node &z : g)
        if ((z.op == 's' || z.op == 'c') && z.c.lo != z.c.hi)
            throw std::runtime_error("expected fixed dyadic coefficients");
    // At a real input cell take p(z)=0 with interval constants v.extra,
    // representing the complete tube. jacobian(...,0) uses step H/pieces.
    if (pieces != rho)
        throw std::runtime_error("expected rho pieces");
    Graph a = g;
    int p = order;
    Z peak = 0, sensitivity = 0;
    int failures = 0, first = -1;
    Vec gains(dim, unit);
    for (int j = 0; j < count; ++j) {
        Boxes init(dim), real(dim);
        for (Box &x : init)
            read_box(x);
        for (Box &x : real)
            read_box(x);
        for (int i = 0; i < dim; ++i) {
            // Independent interval enclosure for real times.
            a[i].p[0] = (real[i].lo + real[i].hi) >> 1;
            a[i].extra = {real[i].hi - a[i].p[0]};
        }
        if (!norm_check(g, init, peak, sensitivity)) {
            if (failures++ == 0)
                first = j;
        }
        order = 0;
        Mat M = jacobian(a, 0);
        for (Z &z : gains)
            z += unit;
        gains = propagate(M, gains);
        order = p;
    }
    std::cout << "norms " << failures << " " << first << " " << peak << " " << sensitivity << " "
              << magnitude(gains) << "\n";
}

// This mode is used only after a uniform proof of the degree and bit
// budget. It returns coefficients, without rechecking any error bounds.
void run_priced(Graph &g, int count) {
    int len;
    if (!(std::cin >> len) || len < 1 || len > count)
        throw std::runtime_error("readout size");
    std::vector<int> keep(count, 0);
    for (int k = 0; k < len; ++k) {
        int j;
        if (!(std::cin >> j) || j < 0 || j >= count || keep[j])
            throw std::runtime_error("invalid event cell");
        keep[j] = 1;
    }
    Vec center(dim);
    for (Z &z : center)
        if (!(std::cin >> z))
            throw std::runtime_error("initial data missing");
    std::cout << std::hex;
    for (int j = 0; j < count; ++j) {
        predict(g, center);
        for (int i = 0; i < dim; ++i) {
            center[i] = 0;
            for (const Z &x : g[i].p) {
                center[i] += x;
                if (keep[j])
                    std::cout << x << " ";
            }
            if (keep[j])
                std::cout << '\n';
        }
    }
}
} // namespace cellbudget
