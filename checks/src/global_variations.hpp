// Signed transport of independent incoming uncertainties. The center orbit
// has its own certificate. Here P may be any low-order approximation to it
// with a known uniform remainder. Included in global_taylor.cpp.
struct Variation {
    Mat end, size, defect;
    Variation(int n) : end(n, Vec(n)), size(n, Vec(n)), defect(n, Vec(n)) {}
};

// Extend the arithmetic graph to D(P) Phi * u, keeping P fixed.
Graph differential(const Graph &g, std::vector<int> &indices) {
    Graph a(2 * dim);
    std::vector<int> p(g.size()), d(g.size());
    for (int i = 0; i < 2 * dim; ++i) {
        a[i].op = 'i';
        a[i].i = i;
    }
    for (int i = 0; i < dim; ++i) {
        p[i] = i;
        d[i] = dim + i;
    }
    auto add = [&](char op, int i, int j) {
        int ix = static_cast<int>(a.size());
        a.emplace_back();
        Node &u = a.back();
        u.op = op;
        u.i = i;
        u.j = j;
        return ix;
    };
    int zero = add('c', 0, 0);
    for (size_t k = dim; k < g.size(); ++k) {
        const Node &v = g[k];
        int i = v.i, j = v.j;
        p[k] = add(v.op, p[i], p[j]);
        if (v.op == 's' || v.op == 'c') {
            a.back().c = v.c;
            a.back().split();
        }
        if (v.op == 'c')
            d[k] = zero;
        else if (v.op == 's') {
            d[k] = add('s', d[i], 0);
            a.back().c = v.c;
            a.back().split();
        } else if (v.op == '+')
            d[k] = add('+', d[i], d[j]);
        else if (v.op == '*') {
            int x = add('*', d[i], p[j]), y = add('*', p[i], d[j]);
            d[k] = add('+', x, y);
        } else
            throw std::runtime_error("unsupported node in differential");
    }
    indices.assign(dim, zero);
    for (int i : out)
        indices.push_back(d[i]);
    return a;
}

Variation linear_model(const Graph &g, Graph &deriv, std::vector<int> &outputs) {
    const int n = dim;
    Variation v(n);
    Vec center(2 * n);
    for (int j = 0; j < n; ++j) {
        deriv[j].p = g[j].p;
        center[j] = g[j].p[0];
    }
    dim = 2 * n;
    out.swap(outputs);
    for (int j = 0; j < n; ++j) {
        center[n + j] = unit;
        predict(deriv, center, n);
        Vec residual = defect(deriv);
        center[n + j] = 0;
        for (int i = 0; i < n; ++i) {
            const Vec &p = deriv[n + i].p;
            v.defect[i][j] = residual[n + i];
            for (const Z &q : p) {
                v.end[i][j] += q;
                v.size[i][j] += abs(q);
            }
        }
    }
    out.swap(outputs);
    dim = n;
    return v;
}

// Bounds for nominal error b, nonlinear increment d and its part n left
// after subtraction of the linearization at the polynomial, node by node.
Vec nonlinear(const Graph &g, const Vec &p, const Vec &initial, const Vec &tube) {
    Vec b(g.size()), d(g.size()), n(g.size());
    for (size_t k = 0; k < g.size(); ++k) {
        const Node &v = g[k];
        int i = v.i, j = v.j;
        if (v.op == 'i') {
            b[k] = initial[k];
            d[k] = tube[k];
        } else if (v.op == '+') {
            b[k] = b[i] + b[j];
            d[k] = d[i] + d[j];
            n[k] = n[i] + n[j];
        } else if (v.op == 's') {
            Z a = v.c.magnitude();
            b[k] = up(a * b[i]);
            d[k] = up(a * d[i]);
            n[k] = up(a * n[i]);
        } else if (v.op == '*') {
            Z rem = b[i] * d[j] + b[j] * d[i] + d[i] * d[j];
            b[k] = up(p[i] * b[j] + p[j] * b[i] + b[i] * b[j]);
            d[k] = up(p[i] * d[j] + p[j] * d[i] + rem);
            n[k] = up(p[i] * n[j] + p[j] * n[i] + rem);
        } else if (v.op != 'c')
            throw std::runtime_error("bad node");
    }
    Vec r(dim);
    for (int i = 0; i < dim; ++i)
        r[i] = ceil_div(abs(step_num) * n[out[i]], step_den);
    return r;
}

Mat identity_matrix() {
    Mat a(dim, Vec(dim));
    for (int i = 0; i < dim; ++i)
        a[i][i] = unit;
    return a;
}

void left_multiply(const Mat &v, Mat &m) {
    Mat z(dim, Vec(dim));
    for (int i = 0; i < dim; ++i)
        for (int k = 0; k < dim; ++k) {
            if (v[i][k] == 0)
                continue;
            for (int j = 0; j < dim; ++j)
                if (m[k][j] != 0)
                    addmul(z[i][j], v[i][k], m[k][j]);
        }
    for (Vec &r : z)
        for (Z &a : r)
            a >>= bits;
    m.swap(z);
}

Vec transport(const std::vector<Mat> &signed_maps, const Mat &errors) {
    Vec r(dim);
    for (size_t k = 0; k < errors.size(); ++k)
        for (int i = 0; i < dim; ++i)
            for (int j = 0; j < dim; ++j)
                addmul(r[i], abs(signed_maps[k][i][j]), errors[k][j]);
    for (Z &a : r)
        a = up(a);
    return r;
}

Vec positive_apply(const Mat &a, const Vec &x) {
    Vec z(dim);
    for (int i = 0; i < dim; ++i) {
        for (int j = 0; j < dim; ++j)
            addmul(z[i], a[i][j], x[j]);
        z[i] = up(z[i]);
    }
    return z;
}

bool lift_box(const Graph &g, const Vec &p, const Vec &b, const Mat &A, const Variation &V,
              const std::vector<Mat> &signed_maps, Mat &errors, Vec &tube,
              const Vec *forcing = nullptr, Mat *linear_input = nullptr,
              Vec *nonlinear_tube = nullptr) {
    Vec incoming = transport(signed_maps, errors);
    Vec independent = incoming;
    int generators = linear_input ? int(linear_input->size()) : 0;
    if (linear_input)
        for (const Vec &a : *linear_input)
            for (int j = 0; j < dim; ++j)
                incoming[j] += abs(a[j]);
    Vec linear = positive_apply(V.size, incoming), residual = positive_apply(V.defect, incoming);
    if (forcing)
        for (int i = 0; i < dim; ++i)
            residual[i] += (*forcing)[i];
    Z sum = 0;
    for (const Vec &e : errors)
        for (const Z &x : e)
            sum += x;
    Z rounding = up(sum);
    tube = linear;
    for (Z &t : tube)
        t += 1 + ((t + 31) >> 5);
    for (int iter = 0; iter < 24; ++iter) {
        if (*std::max_element(tube.begin(), tube.end()) >= guard)
            return false;
        Vec defect = nonlinear(g, p, b, tube);
        for (int i = 0; i < dim; ++i)
            defect[i] += residual[i];
        Vec remainder = propagate(A, defect);
        bool ok = true;
        for (int i = 0; i < dim; ++i) {
            Z r = linear[i] + remainder[i];
            if (r >= tube[i]) {
                ok = false;
                tube[i] = r + 1 + ((r + 31) >> 5);
            }
        }
        if (ok) {
            if (nonlinear_tube) {
                *nonlinear_tube = positive_apply(V.size, independent);
                for (int i = 0; i < dim; ++i)
                    (*nonlinear_tube)[i] += remainder[i];
            }
            if (linear_input) {
                for (Vec &a : *linear_input) {
                    Vec z(dim);
                    for (int i = 0; i < dim; ++i)
                        for (int j = 0; j < dim; ++j)
                            addmul(z[i], V.end[i][j], a[j]);
                    for (Z &x : z)
                        x >>= bits;
                    a.swap(z);
                }
                rounding += generators;
            }
            for (Z &x : remainder)
                x += rounding;
            errors.push_back(std::move(remainder));
            return true;
        }
    }
    return false;
}

void run_variation(Graph &g, int count, bool linear = false) {
    int tests;
    if (pieces != 1 || !(std::cin >> tests) || tests < 1 || tests > 100 || dim > 128)
        throw std::runtime_error("bad variation input");
    std::vector<Mat> errors(tests, Mat(1, Vec(dim)));
    for (Mat &e : errors)
        for (Z &x : e[0])
            if (!(std::cin >> x) || x < 0)
                throw std::runtime_error("bad initial variation");
    int gen = 0;
    if (linear && (!(std::cin >> gen) || gen < 1 || gen > 128))
        throw std::runtime_error("bad generator count");
    std::vector<Mat> factors(tests, Mat(gen, Vec(dim)));
    if (linear)
        for (Mat &A : factors)
            for (Vec &v : A)
                for (Z &a : v)
                    if (!(std::cin >> a))
                        throw std::runtime_error("bad generator input");
    std::vector<int> outputs;
    Graph deriv = differential(g, outputs);
    std::vector<Mat> signed_maps;
    signed_maps.push_back(identity_matrix());
    std::cout << std::hex;
    for (int k = 0; k < count; ++k) {
        Vec b(dim), p;
        for (int i = 0; i < dim; ++i) {
            if (!(std::cin >> b[i]) || b[i] < 0)
                throw std::runtime_error("bad nominal radius");
            for (Z &a : g[i].p)
                if (!(std::cin >> a))
                    throw std::runtime_error("missing nominal coefficients");
        }
        Z saved = guard;
        guard = 0; // linearization about P, no guard. Perturbations are separate.
        Mat A = jacobian(g, 0, &p);
        guard = saved;
        Variation V = linear_model(g, deriv, outputs);
        for (int j = 0; j < tests; ++j) {
            Vec tube, small;
            if (errors[j].empty() ||
                !lift_box(g, p, b, A, V, signed_maps, errors[j], tube, nullptr,
                          linear ? &factors[j] : nullptr, linear ? &small : nullptr)) {
                errors[j].clear();
                std::cout << "!\n";
            } else {
                for (const Z &z : tube)
                    std::cout << z << ' ';
                if (linear)
                    for (const Z &z : small)
                        std::cout << z << ' ';
                std::cout << '\n';
            }
        }
        if (std::all_of(errors.begin(), errors.end(), [](const Mat &e) { return e.empty(); }))
            throw std::runtime_error("all variation guards failed at cell " + std::to_string(k));
        if (k + 1 < count) {
            for (Mat &m : signed_maps)
                left_multiply(V.end, m);
            signed_maps.push_back(identity_matrix());
        }
    }
}

// Validate the nominal chain itself by the signed construction. A Taylor
// polynomial P of full degree n supplies both the reference and its defect.
// Its first m coefficients suffice for the approximate variational equation.
// Optional box resets limit storage and product work to a fixed block.
void run_signed(Graph &g, int count) {
    int n = order, m, block;
    if (pieces != 1 || !(std::cin >> m >> block) || m < 1 || m > n || block < 1 || dim > 128)
        throw std::runtime_error("bad signed parameters");
    Vec center(dim);
    Mat errors(1, Vec(dim));
    for (int i = 0; i < dim; ++i) {
        Box v;
        read_box(v);
        center[i] = (v.lo + v.hi) >> 1;
        errors[0][i] = v.hi - center[i];
    }
    order = m;
    std::vector<int> outputs;
    Graph deriv = differential(g, outputs);
    Graph h = g;
    for (Node &a : h)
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
        if (!lift_box(h, p, b, A, V, maps, errors, tube, &residual))
            throw std::runtime_error("signed guard failed at cell " + std::to_string(cell));
        for (int i = 0; i < dim; ++i) {
            std::cout << tube[i] << " " << residual[i];
            center[i] = 0;
            for (const Z &a : g[i].p) {
                center[i] += a;
                std::cout << " " << a;
            }
            std::cout << '\n';
        }
        if (cell + 1 < count) {
            for (Mat &a : maps)
                left_multiply(V.end, a);
            maps.push_back(identity_matrix());
            if ((cell + 1) % block == 0) {
                Vec r = transport(maps, errors);
                maps.assign(1, identity_matrix());
                errors.assign(1, r);
            }
        }
    }
    order = n;
}
