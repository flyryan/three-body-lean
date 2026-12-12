// A quadratic model in independent parameters, with signed propagation of
// remainder boxes. Included after global_variations.hpp. All bounds in ulps.
namespace quadratic {
struct Model {
    Mat coeff; // time index first, then first- and second-degree coefficients
    Vec l1, l2;
    Z one, two, cost1, cost2, cost3, cost4; // coefficient norms and omitted terms
    Model(int n) : coeff(order + 1, Vec(n)), l1(order + 1), l2(order + 1) {}
};

Z times(const Z &a, const Z &b) { return up(a * b); }
Z divide(const Z &a, int shift) { return -((-a) >> shift); }

Z tail(const Vec &a, const Vec &b) {
    Z x = 0, y = 0;
    for (int i = 1; i <= order; ++i) {
        y += b[order + 1 - i];
        addmul(x, a[i], y);
    }
    return x;
}

Vec strengths(const Graph &g, const std::vector<Model> &models, int s, Vec &residual, bool formal) {
    // p_i is a dyadic nominal node computed by predict. err_i bounds its
    // discrepancy from the exact graph applied to the reduced polynomial.
    Vec delta(g.size()), error(g.size());
    for (size_t l = 0; l < g.size(); ++l) {
        const Model &m = models[l];
        const Node &z = g[l];
        int i = z.i, j = z.j;
        Z d1 = divide(m.one, s), d2 = divide(m.two, 2 * s);
        delta[l] = d1 + d2;
        if (z.op == '+')
            error[l] = error[i] + error[j];
        if (z.op == 's' || z.op == '*') {
            Z cost = divide(m.cost1, s) + divide(m.cost2, 2 * s);
            if (z.op == 's') {
                error[l] = cost + up(z.c.magnitude() * error[i] + z.rad * delta[i]);
            } else {
                if (!formal)
                    cost += divide(m.cost3, 3 * s) + divide(m.cost4, 4 * s);
                error[l] =
                    cost + up((g[i].norm + g[i].err + delta[i]) * error[j] +
                              (g[j].norm + g[j].err + delta[j]) * error[i] + error[i] * error[j] +
                              g[i].err * delta[j] + g[j].err * delta[i]);
            }
        }
    }
    for (int i = 0; i < dim; ++i) {
        int r = out[i];
        residual[i] = ceil_div(abs(step_num) * (error[r] + divide(models[r].l1[order], s) +
                                                divide(models[r].l2[order], 2 * s)),
                               step_den);
    }
    for (size_t i = 0; i < g.size(); ++i)
        delta[i] += error[i];
    return delta;
}

void predict_model(Graph &g, std::vector<Model> &models, const Mat &columns, int gen) {
    const int n = gen + gen * (gen + 1) / 2;
    Vec center(dim);
    for (int i = 0; i < dim; ++i)
        center[i] = g[i].p[0];
    predict(g, center, dim); // fixed polynomial, just evaluate the graph
    defect(g);               // sets err and norm at each node
    for (int i = 0; i < dim; ++i)
        models[i].coeff[0] = columns[i];
    for (int k = 0; k <= order; ++k) {
        for (size_t l = dim; l < g.size(); ++l) {
            Node &z = g[l];
            const Model &x = models[z.i];
            const Model &y = models[z.j];
            Vec &row = models[l].coeff[k];
            if (z.op == '+') {
                for (int a = 0; a < n; ++a)
                    row[a] = x.coeff[k][a] + y.coeff[k][a];
            } else if (z.op == 's') {
                for (int a = 0; a < n; ++a)
                    row[a] = down(x.coeff[k][a] * z.mid);
            } else if (z.op == '*') {
                for (Z &a : row)
                    a = 0;
                for (int b = 0; b <= k; ++b) {
                    const Vec &r = x.coeff[b];
                    const Vec &t = y.coeff[k - b];
                    const Z &u = g[z.i].p[b];
                    const Z &v = g[z.j].p[k - b];
                    if (u != 0)
                        for (int a = 0; a < n; ++a)
                            if (t[a] != 0)
                                addmul(row[a], u, t[a]);
                    if (v != 0)
                        for (int a = 0; a < n; ++a)
                            if (r[a] != 0)
                                addmul(row[a], v, r[a]);
                    int h = gen;
                    for (int i = 0; i < gen; ++i) {
                        if (r[i] == 0 && t[i] == 0) {
                            h += gen - i;
                            continue;
                        }
                        if (r[i] != 0)
                            for (int j = i; j < gen; ++j)
                                if (t[j] != 0)
                                    addmul(row[h + j - i], r[i], t[j]);
                        if (t[i] != 0)
                            for (int j = i + 1; j < gen; ++j)
                                if (r[j] != 0)
                                    addmul(row[h + j - i], r[j], t[i]);
                        h += gen - i;
                    }
                }
                for (Z &a : row)
                    a >>= bits;
            }
        }
        if (k < order)
            for (int i = 0; i < dim; ++i) {
                const Vec &z = models[out[i]].coeff[k];
                Vec &x = models[i].coeff[k + 1];
                Z den = step_den * (k + 1);
                for (int a = 0; a < n; ++a)
                    x[a] = (step_num * z[a]) / den;
            }
    }
    for (size_t l = 0; l < g.size(); ++l) {
        Model &m = models[l];
        m.one = 0;
        m.two = 0;
        for (int k = 0; k <= order; ++k) {
            m.l1[k] = 0;
            m.l2[k] = 0;
            const Vec &z = m.coeff[k];
            for (int a = 0; a < gen; ++a)
                m.l1[k] += abs(z[a]);
            for (int a = gen; a < n; ++a)
                m.l2[k] += abs(z[a]);
            m.one += m.l1[k];
            m.two += m.l2[k];
        }
        const Node &z = g[l];
        if (z.op == '*' || z.op == 's') {
            m.cost1 = gen * (order + 1);
            m.cost2 = (n - gen) * (order + 1);
        }
        if (z.op == '*') {
            const Model &a = models[z.i];
            const Model &b = models[z.j];
            Vec x = g[z.i].p, y = g[z.j].p;
            for (Z &v : x)
                v = abs(v);
            for (Z &v : y)
                v = abs(v);
            m.cost1 += up(tail(x, b.l1) + tail(y, a.l1));
            m.cost2 += up(tail(x, b.l2) + tail(y, a.l2) + tail(a.l1, b.l1));
            m.cost3 = up(a.one * b.two + a.two * b.one);
            m.cost4 = up(a.two * b.two);
        }
    }
    // Rounding of each integrated input coefficient < 1 ulp. Its
    // derivative has k ulps at degree k-1. This applies also to outputs
    // equal to inputs or constant zero, whether or not they are exact.
}

Vec nonlinear_part(const Graph &g, const Vec &p, const Vec &b0, const Vec &delta, const Vec &tube) {
    // For exact center Y and displacement Q,
    // e = X-Y-Q, after evaluating each node on the three arguments.
    // delta bounds node(P+Q)-node(P), b bounds node(Y)-node(P).
    // n bounds node(X)-node(Y)-[node(P+Q)-node(P)]-Dnode(P)e.
    Vec b(g.size()), e(g.size()), n(g.size());
    for (size_t l = 0; l < g.size(); ++l) {
        const Node &z = g[l];
        int i = z.i, j = z.j;
        if (z.op == 'i') {
            b[l] = b0[l];
            e[l] = tube[l];
        } else if (z.op == '+') {
            b[l] = b[i] + b[j];
            e[l] = e[i] + e[j];
            n[l] = n[i] + n[j];
        } else if (z.op == 's') {
            Z a = z.c.magnitude();
            b[l] = times(a, b[i]);
            e[l] = times(a, e[i]);
            n[l] = times(a, n[i]);
        } else if (z.op == '*') {
            b[l] = up(p[i] * b[j] + p[j] * b[i] + b[i] * b[j]);
            Z r = b[i] * (delta[j] + e[j]) + b[j] * (delta[i] + e[i]) + delta[i] * e[j] +
                  delta[j] * e[i] + e[i] * e[j];
            e[l] = up(p[i] * e[j] + p[j] * e[i] + r);
            n[l] = up(p[i] * n[j] + p[j] * n[i] + r);
        } else if (z.op != 'c')
            throw std::runtime_error("invalid perturbation node");
    }
    Vec q(dim);
    for (int i = 0; i < dim; ++i)
        q[i] = ceil_div(abs(step_num) * n[out[i]], step_den);
    return q;
}

bool enclose(const Graph &g, const Vec &p, const Vec &b, const Mat &A, const Variation &V,
             const Vec &delta, const Vec &residual, const std::vector<Mat> &signed_maps,
             Mat &errors, Vec &tube) {
    Vec incoming = transport(signed_maps, errors);
    Vec linear = positive_apply(V.size, incoming);
    Vec defect = positive_apply(V.defect, incoming);
    Z sum = 0;
    for (const Vec &e : errors)
        for (const Z &x : e)
            sum += x;
    Z rounding = up(sum);
    for (int i = 0; i < dim; ++i)
        defect[i] += residual[i];
    tube = linear;
    for (Z &t : tube)
        t += 1 + ((t + 31) >> 5);
    for (int iter = 0; iter < 24; ++iter) {
        if (*std::max_element(tube.begin(), tube.end()) >= guard)
            return false;
        Vec rem = nonlinear_part(g, p, b, delta, tube);
        for (int i = 0; i < dim; ++i)
            rem[i] += defect[i];
        Vec remainder = propagate(A, rem);
        bool ok = true;
        for (int i = 0; i < dim; ++i) {
            Z r = linear[i] + remainder[i];
            if (r >= tube[i]) {
                tube[i] = r + 1 + ((r + 31) >> 5);
                ok = false;
            }
        }
        if (ok) {
            for (Z &x : remainder)
                x += rounding;
            errors.push_back(std::move(remainder));
            return true;
        }
    }
    return false;
}

void run_models(Graph &g, int count) {
    int tests, gen;
    if (pieces != 1 || !(std::cin >> tests >> gen) || tests < 1 || tests > 100 || dim > 128 ||
        gen < 1 || gen > 32 || order > 120)
        throw std::runtime_error("bad model parameters");
    int n = gen + gen * (gen + 1) / 2;
    std::vector<Mat> errors(tests, Mat(1, Vec(dim)));
    std::vector<int> shifts(tests);
    for (int i = 0; i < tests; ++i) {
        if (!(std::cin >> shifts[i]) || shifts[i] < -513 || shifts[i] > 512)
            throw std::runtime_error("bad model shift");
        for (Z &x : errors[i][0])
            if (!(std::cin >> x) || x < 0)
                throw std::runtime_error("bad initial remainder");
    }
    Mat columns(dim, Vec(n));
    for (Vec &row : columns)
        for (Z &x : row)
            if (!(std::cin >> x))
                throw std::runtime_error("missing coefficients");
    std::vector<int> outputs;
    Graph deriv = differential(g, outputs);
    std::vector<Mat> maps(1, identity_matrix());
    std::vector<Model> models;
    for (size_t i = 0; i < g.size(); ++i)
        models.emplace_back(n);
    std::cout << std::hex;
    for (int t = 0; t < count; ++t) {
        int emit;
        if (!(std::cin >> emit) || (emit != 0 && emit != 1))
            throw std::runtime_error("bad model readout flag");
        Vec b(dim), p;
        for (int i = 0; i < dim; ++i) {
            if (!(std::cin >> b[i]) || b[i] < 0)
                throw std::runtime_error("missing nominal bound");
            for (Z &x : g[i].p)
                if (!(std::cin >> x))
                    throw std::runtime_error("missing polynomial");
        }
        Z keep = guard;
        guard = 0;
        Mat A = jacobian(g, 0, &p);
        guard = keep;
        Variation V = linear_model(g, deriv, outputs);
        predict_model(g, models, columns, gen);
        for (int j = 0; j < tests; ++j) {
            if (errors[j].empty()) {
                std::cout << "!\n";
                continue;
            }
            Vec residual(dim), tube;
            // A negative encoding requests the truncated normed algebra
            // for sensitivities only. All products of degree >2 vanish.
            bool formal = shifts[j] < 0;
            int s = formal ? -shifts[j] - 1 : shifts[j];
            Vec delta = strengths(g, models, s, residual, formal);
            Z sum = order * (order + 1) / 2;
            Z rounding = divide(sum * gen, s) + divide(sum * (n - gen), 2 * s);
            for (Z &x : residual)
                x += rounding;
            if (!enclose(g, p, b, A, V, delta, residual, maps, errors[j], tube)) {
                errors[j].clear();
                std::cout << "!\n";
            } else {
                for (int i = 0; i < dim; ++i)
                    std::cout << delta[i] + tube[i] << ' ';
                for (const Z &x : tube)
                    std::cout << x << ' ';
                std::cout << '\n';
            }
        }
        if (emit)
            for (int i = 0; i < dim; ++i) {
                for (const Vec &row : models[i].coeff)
                    for (const Z &z : row)
                        std::cout << z << ' ';
                std::cout << '\n';
            }
        if (std::all_of(errors.begin(), errors.end(), [](const Mat &e) { return e.empty(); }))
            throw std::runtime_error("all quadratic guards failed at cell " + std::to_string(t));
        if (t + 1 < count) {
            for (int i = 0; i < dim; ++i) {
                columns[i] = models[i].coeff[0];
                for (int k = 1; k <= order; ++k)
                    for (int a = 0; a < n; ++a)
                        columns[i][a] += models[i].coeff[k][a];
            }
            for (Mat &a : maps)
                left_multiply(V.end, a);
            maps.push_back(identity_matrix());
        }
    }
}
} // namespace quadratic
