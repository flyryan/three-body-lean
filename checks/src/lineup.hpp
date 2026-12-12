// Polynomial paths affine in four free parameters. Included in global_taylor.cpp.
// The negative diagonal in the error comparison is important on the long legs.
namespace lineup {
// A complex disc with real dyadic center. Inputs in the varying columns
// may be complex. The independent time on each mesh cell stays real.
struct Disc {
    Z z, r;
    static Disc box(const Box &b) {
        Z mid = (b.lo + b.hi) >> 1;
        return {mid, b.hi - mid};
    }
    Z magnitude() const { return abs(z) + r; }
    Disc operator+(const Disc &b) const { return {z + b.z, r + b.r}; }
    Disc operator*(const Disc &b) const {
        if ((z == 0 && r == 0) || (b.z == 0 && b.r == 0))
            return {};
        Z prod = z * b.z;
        Z center = down(prod);
        Z err = prod - (center << bits);
        return {center, up(err + abs(z) * b.r + abs(b.z) * r + r * b.r)};
    }
};
using Discs = std::vector<Disc>;

Mat comparison(const Graph &g, int part, const Vec &lin, Vec &diagonal) {
    Box z{(unit * part) / pieces, ceil_div(unit * (part + 1), pieces)};
    Discs b(g.size());
    std::vector<Discs> D(g.size(), Discs(dim));
    for (size_t a = 0; a < g.size(); ++a) {
        const Node &v = g[a];
        int i = v.i, j = v.j;
        if (v.op == 'i') {
            Box t{v.p[order], v.p[order]};
            for (int k = order - 1; k >= 0; --k)
                t = t * z + Box{v.p[k], v.p[k]};
            b[a] = Disc::box(t);
            b[a].r += guard + lin[i];
            D[a][i] = {unit, 0};
        } else if (v.op == 'c') {
            b[a] = Disc::box(v.c);
        } else if (v.op == '+') {
            b[a] = b[i] + b[j];
            for (int d = 0; d < dim; ++d)
                D[a][d] = D[i][d] + D[j][d];
        } else if (v.op == 's') {
            Disc c = Disc::box(v.c);
            b[a] = b[i] * c;
            for (int d = 0; d < dim; ++d)
                D[a][d] = D[i][d] * c;
        } else if (v.op == '*') {
            b[a] = b[i] * b[j];
            for (int d = 0; d < dim; ++d)
                D[a][d] = D[i][d] * b[j] + D[j][d] * b[i];
        } else
            throw std::runtime_error("Unsupported comparison node");
    }
    Mat A(dim, Vec(dim));
    for (int i = 0; i < dim; ++i) {
        const Disc &d = D[out[i]][i];
        diagonal.push_back(ceil_div(step_num * (d.z + d.r), step_den * pieces));
        for (int j = 0; j < dim; ++j)
            if (i != j)
                A[i][j] = ceil_div(step_num * D[out[i]][j].magnitude(), step_den * pieces);
    }
    return A;
}

void run(Graph &g, int count, bool proof) {
    const int n = dim;
    int cols;
    if (!(std::cin >> cols) || cols < 1 || cols > 6 || n != 13 || step_num <= 0)
        throw std::runtime_error("Invalid lineup data");
    Mat init(1 + cols, Vec(n));
    for (auto &p : init)
        for (Z &a : p)
            if (!(std::cin >> a))
                throw std::runtime_error("Missing parameter");
    Vec err(n);
    if (proof)
        for (Z &a : err)
            if (!(std::cin >> a) || a < 0)
                throw std::runtime_error("Missing initial error");
    std::vector<int> ix;
    Graph dg = differential(g, ix);
    std::cout << std::hex;
    for (int cell = 0; cell < count; cell++) {
        for (const auto &x : init[0])
            if (abs(x) > 64 * unit)
                throw std::runtime_error("Lineup predictor left its numerical range at cell " +
                                         std::to_string(cell));
        predict(g, init[0]);
        Vec residual(n), lin(n);
        if (proof)
            residual = defect(g);
        Vec b(2 * n);
        for (int i = 0; i < n; i++) {
            dg[i].p = g[i].p;
            b[i] = init[0][i];
            if (proof)
                g[i].extra.assign(order + 1, 0);
        }
        dim = 2 * n;
        out.swap(ix);
        for (int col = 1; col <= cols; col++) {
            for (int i = 0; i < n; i++)
                b[i + n] = init[col][i];
            predict(dg, b, n);
            if (proof) {
                const Vec extra = defect(dg);
                for (int i = 0; i < n; i++) {
                    residual[i] += extra[i + n];
                    for (int k = 0; k <= order; k++)
                        g[i].extra[k] += abs(dg[i + n].p[k]);
                }
            }
            for (int i = 0; i < n; i++) {
                init[col][i] = 0;
                for (auto &a : dg[i + n].p)
                    init[col][i] += a;
            }
        }
        out.swap(ix);
        dim = n;
        for (int i = 0; i < n; i++) {
            init[0][i] = 0;
            for (auto &a : g[i].p)
                init[0][i] += a;
        }
        if (!proof)
            continue;
        // The absolute coefficient sums enclose the four varying columns
        // over the full cell and the entire normalized parameter cube.
        Vec p(g.size());
        for (int i = 0; i < n; i++)
            for (auto &a : g[i].extra)
                lin[i] += a;
        for (size_t k = 0; k < g.size(); k++)
            p[k] = g[k].norm + g[k].err;
        const Vec quad = nonlinear(g, p, Vec(n), lin);
        for (int i = 0; i < n; i++)
            residual[i] += quad[i];
        Vec maximum(n);
        for (int part = 0; part < pieces; part++) {
            Vec diag;
            Mat A = comparison(g, part, lin, diag);
            Z c = 0;
            for (auto &d : diag)
                if (d < 0)
                    c = std::max(c, Z(-d));
            for (int i = 0; i < n; i++)
                A[i][i] = diag[i] + c;
            // Shift the componentwise comparison by c I. For the step
            // endpoint exp(-c) multiplies the initial error. Bound from
            // below exp(c) by the first nine terms with downward rounding.
            Z sum = unit, term = unit;
            for (int i = 1; i <= 8; i++) {
                term = (c * term) / (unit * i);
                sum += term;
            }
            for (int i = 0; i < n; i++)
                err[i] = ceil_div(unit * err[i], sum) + ceil_div(residual[i], pieces);
            err = propagate(A, err);
            for (int i = 0; i < n; i++) {
                Z interior = ceil_div(err[i] * sum, unit);
                maximum[i] = std::max(maximum[i], interior);
                if (interior >= guard)
                    throw std::runtime_error("Lineup guard exceeded at cell " +
                                             std::to_string(cell));
            }
        }
        for (int i = 0; i < n; i++) {
            Z delta = maximum[i] + lin[i];
            for (int k = 1; k <= order; k++)
                delta += abs(g[i].p[k]);
            std::cout << g[i].p[0] << " " << delta << " ";
        }
        std::cout << '\n';
    }
    for (const auto &p : init) {
        for (const auto &a : p)
            std::cout << a << " ";
        std::cout << '\n';
    }
    if (proof) {
        for (const auto &a : err)
            std::cout << a << " ";
        std::cout << '\n';
    }
}
// Retain signs over the entire arc using a matrix for the effect of each
// previous local error. The graph linearization is about a real point.
// Absolute magnitudes in lift_box work equally for complex deviations.
void transported(Graph &g, int count) {
    const int n = order, m = pieces;
    int cols;
    if (!(std::cin >> cols) || cols < 0 || cols > 9 || dim != 13 || step_num <= 0 || m < 1 || m > n)
        throw std::runtime_error("Invalid transport data");
    pieces = 1;
    Vec center(dim);
    Mat factors(cols, Vec(dim)), errors(1, Vec(dim));
    for (auto &x : center)
        if (!(std::cin >> x))
            throw std::runtime_error("Missing initial state");
    for (auto &row : factors)
        for (auto &x : row)
            if (!(std::cin >> x))
                throw std::runtime_error("Missing column");
    for (auto &x : errors[0])
        if (!(std::cin >> x) || x < 0)
            throw std::runtime_error("Missing radius");
    order = m;
    std::vector<int> outputs;
    Graph deriv = differential(g, outputs);
    Graph h = g;
    for (auto &a : h)
        a.p.resize(m + 1);
    std::vector<Mat> maps(1, identity_matrix());
    std::cout << std::hex;
    for (int cell = 0; cell < count; ++cell) {
        order = n;
        predict(g, center);
        Vec residual = defect(g);
        order = m;
        Vec b(dim), p, tube;
        for (int i = 0; i < dim; ++i) {
            for (int j = 0; j <= m; ++j)
                h[i].p[j] = g[i].p[j];
            for (int j = m + 1; j <= n; ++j)
                b[i] += abs(g[i].p[j]);
        }
        Z saved = guard;
        guard = 0;
        Mat A = jacobian(h, 0, &p);
        guard = saved;
        Variation V = linear_model(h, deriv, outputs);
        if (!lift_box(h, p, b, A, V, maps, errors, tube, &residual, &factors))
            throw std::runtime_error("Lineup transport failed at cell " + std::to_string(cell));
        for (int i = 0; i < dim; i++) {
            // Evaluate the nominal real polynomial on [0,1] by interval
            // Horner. The added tube also covers complex input changes.
            Z lo = 0, hi = 0;
            for (int k = n; k >= 0; k--) {
                lo = g[i].p[k] + std::min(Z(0), lo);
                hi = g[i].p[k] + std::max(Z(0), hi);
            }
            Z mid = (lo + hi) >> 1;
            std::cout << mid << " " << (hi - mid + tube[i]) << " ";
            center[i] = 0;
            for (const Z &a : g[i].p)
                center[i] += a;
        }
        std::cout << '\n';
        for (Mat &M : maps)
            left_multiply(V.end, M);
        maps.push_back(identity_matrix());
    }
    order = n;
    auto print_row = [](const Vec &row) {
        for (const auto &a : row)
            std::cout << a << " ";
        std::cout << '\n';
    };
    print_row(center);
    for (const auto &v : factors)
        print_row(v);
    print_row(transport(maps, errors));
}
} // namespace lineup
