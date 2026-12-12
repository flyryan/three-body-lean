// Homogeneous coefficients of an invariant graph in three input parameters.
// Included in global_taylor.cpp. Only the interval enclosure of a coefficient
// belongs to the protocol. No residual tolerance is used in linear solves.
using BoxMat = std::vector<Boxes>;
Box neg(const Box &x) { return {-x.hi, -x.lo}; }

Box inverse_box(const Box &x) {
    if (x.lo <= 0 && x.hi >= 0)
        throw std::runtime_error("singular pivot");
    Z n = unit * unit;
    return {-ceil_div(-n, x.hi), ceil_div(n, x.lo)};
}

Boxes gaussian(BoxMat A, Boxes z) {
    for (int i = 0; i < dim; ++i) {
        int pivot = i;
        Z best = 0;
        for (int j = i; j < dim; ++j) {
            const Box &x = A[j][i];
            Z b = std::max(x.lo, Z(-x.hi));
            if (b > best) {
                best = b;
                pivot = j;
            }
        }
        if (best <= 0)
            throw std::runtime_error("unresolved linear coefficient");
        A[i].swap(A[pivot]);
        std::swap(z[i], z[pivot]);
        Box t = inverse_box(A[i][i]);
        for (int j = i + 1; j < dim; ++j) {
            Box a = A[j][i] * t;
            if (a.lo == 0 && a.hi == 0)
                continue;
            for (int k = i + 1; k < dim; ++k)
                A[j][k] = A[j][k] + neg(a * A[i][k]);
            z[j] = z[j] + neg(a * z[i]);
        }
    }
    for (int i = dim - 1; i >= 0; --i) {
        for (int j = i + 1; j < dim; ++j)
            z[i] = z[i] + neg(A[i][j] * z[j]);
        z[i] = z[i] * inverse_box(A[i][i]);
    }
    return z;
}

void run_pole(const Graph &g) {
    if (order > 48 || dim > 32 || g.size() > 2048)
        throw std::runtime_error("pole series too large");
    Boxes rate(3);
    for (Box &x : rate)
        read_box(x);
    BoxMat initial(4, Boxes(dim));
    for (Boxes &row : initial)
        for (Box &x : row)
            read_box(x);
    int m = order + 1;
    int total = m * (m + 1) * (m + 2) / 6;
    BoxMat p(g.size(), Boxes(total));
    BoxMat du(g.size(), Boxes(dim));
    for (size_t k = 0; k < g.size(); ++k) {
        const Node &v = g[k];
        int i = v.i, j = v.j;
        if (v.op == 'i') {
            p[k][0] = initial[0][k];
            du[k][k] = {unit, unit};
        } else if (v.op == 'c')
            p[k][0] = v.c;
        else if (v.op == 's') {
            p[k][0] = p[i][0] * v.c;
            for (int a = 0; a < dim; ++a)
                du[k][a] = du[i][a] * v.c;
        } else if (v.op == '+') {
            p[k][0] = p[i][0] + p[j][0];
            for (int a = 0; a < dim; ++a)
                du[k][a] = du[i][a] + du[j][a];
        } else if (v.op == '*') {
            p[k][0] = p[i][0] * p[j][0];
            for (int a = 0; a < dim; ++a)
                du[k][a] = du[i][a] * p[j][0] + du[j][a] * p[i][0];
        } else
            throw std::runtime_error("unsupported graph node");
    }
    for (int i : out)
        if (p[i][0].lo > 0 || p[i][0].hi < 0)
            throw std::runtime_error("origin residual excludes zero");
    std::vector<int> indices(m * m * m, -1);
    auto ix = [&](int a, int b, int c) { return ((a * m) + b) * m + c; };
    auto factor = [&](int a) {
        Z t = unit * a;
        return Box{t, t};
    };
    indices[0] = 0;
    std::cout << std::hex;
    int seq = 0;
    for (int n = 1; n <= order; ++n)
        for (int a = 0; a <= n; ++a)
            for (int b = 0; b <= n - a; ++b) {
                int c = n - a - b;
                int l = ++seq;
                indices[ix(a, b, c)] = l;
                std::vector<std::pair<int, int>> pairs;
                for (int x = 0; x <= a; ++x)
                    for (int y = 0; y <= b; ++y)
                        for (int z = 0; z <= c; ++z) {
                            if (x + y + z == 0 || x + y + z == n)
                                continue;
                            int h = indices[ix(x, y, z)], r = indices[ix(a - x, b - y, c - z)];
                            if (h <= 0 || r <= 0 || h >= l || r >= l)
                                throw std::runtime_error("coefficient order");
                            pairs.emplace_back(h, r);
                        }
                for (size_t k = dim; k < g.size(); ++k) {
                    const Node &v = g[k];
                    int i = v.i, j = v.j;
                    if (v.op == 's')
                        p[k][l] = p[i][l] * v.c;
                    if (v.op == '+')
                        p[k][l] = p[i][l] + p[j][l];
                    if (v.op == '*') {
                        Box val = p[i][0] * p[j][l] + p[j][0] * p[i][l];
                        for (auto [h, r] : pairs)
                            val = val + p[i][h] * p[j][r];
                        p[k][l] = val;
                    }
                }
                Box w = factor(a) * rate[0] + factor(b) * rate[1] + factor(c) * rate[2];
                BoxMat eq(dim, Boxes(dim));
                Boxes rhs(dim);
                for (int i = 0; i < dim; ++i) {
                    rhs[i] = p[out[i]][l];
                    for (int j = 0; j < dim; ++j)
                        eq[i][j] = neg(du[out[i]][j]);
                    eq[i][i] = eq[i][i] + w;
                }
                Boxes coeff;
                if (n == 1) {
                    coeff = initial[a ? 1 : (b ? 2 : 3)];
                    for (int i = 0; i < dim; ++i) {
                        Box x;
                        for (int j = 0; j < dim; ++j)
                            x = x + eq[i][j] * coeff[j];
                        if (x.lo > 0 || x.hi < 0)
                            throw std::runtime_error("first mode residual excludes zero");
                    }
                } else
                    coeff = gaussian(eq, rhs);
                for (size_t k = 0; k < g.size(); ++k) {
                    for (int j = 0; j < dim; ++j)
                        p[k][l] = p[k][l] + du[k][j] * coeff[j];
                }
                for (const Box &y : coeff)
                    std::cout << y.lo << " " << y.hi << " ";
                std::cout << "\n";
            }
    if (seq + 1 != total)
        throw std::runtime_error("incomplete expansion");
}
