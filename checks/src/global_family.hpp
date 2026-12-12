// Taylor polynomials in cell time z and an initial parameter x.
// Give z weight 1, x an integer weight stride. The coefficients at level k
// are for z^(k-stride*j) * x^j, j=0..floor(k/stride).
// Included in the internal namespace of global_taylor.cpp.
struct FamilyNode {
    Mat poly;
    Vec mass;
    Z norm, err;
    FamilyNode(int stride) : poly(order + 1), mass(order + 1) {
        for (int k = 0; k <= order; ++k)
            poly[k].resize(1 + k / stride);
    }
};
using Family = std::vector<FamilyNode>;

void family_predict(const Graph &g, Family &a, const Mat &init, int stride) {
    for (int k = 0; k <= order; ++k) {
        for (size_t i = 0; i < g.size(); ++i) {
            const Node &v = g[i];
            Vec &p = a[i].poly[k];
            const Mat &x = a[v.i].poly;
            const Mat &y = a[v.j].poly;
            switch (v.op) {
            case 'i':
                if (k % stride == 0)
                    p.back() = init[i][k / stride];
                break;
            case 'c':
                for (Z &u : p)
                    u = 0;
                if (!k)
                    p[0] = v.mid;
                break;
            case '+':
                for (size_t j = 0; j < p.size(); ++j)
                    p[j] = x[k][j] + y[k][j];
                break;
            case 's':
                for (size_t j = 0; j < p.size(); ++j)
                    p[j] = down(x[k][j] * v.mid);
                break;
            case '*':
                for (Z &u : p)
                    u = 0;
                for (int l = 0; l <= k; ++l) {
                    const Vec &q = x[l];
                    const Vec &r = y[k - l];
                    for (size_t j = 0; j < q.size(); ++j) {
                        if (q[j] == 0)
                            continue;
                        for (size_t t = 0; t < r.size(); ++t)
                            if (r[t] != 0)
                                addmul(p[j + t], q[j], r[t]);
                    }
                }
                for (Z &u : p)
                    u >>= bits;
                break;
            default:
                throw std::runtime_error("bad bivariate opcode");
            }
        }
        if (k < order)
            for (int i = 0; i < dim; ++i) {
                const Vec &f = a[out[i]].poly[k];
                for (int j = 0; j <= k / stride; ++j)
                    a[i].poly[k + 1][j] = (step_num * f[j]) / ((k + 1 - stride * j) * step_den);
            }
    }
}

Vec family_defect(const Graph &g, Family &a, int stride) {
    Z entries = 0;
    for (const Vec &p : a[0].poly)
        entries += p.size();
    for (size_t i = 0; i < g.size(); ++i) {
        const Node &v = g[i];
        FamilyNode &z = a[i];
        const FamilyNode &x = a[v.i];
        const FamilyNode &y = a[v.j];
        z.norm = 0;
        for (int k = 0; k <= order; ++k) {
            z.mass[k] = 0;
            for (const Z &u : z.poly[k])
                z.mass[k] += abs(u);
            z.norm += z.mass[k];
        }
        if (v.op == 'i')
            z.err = 0;
        if (v.op == 'c')
            z.err = v.rad;
        if (v.op == '+')
            z.err = x.err + y.err;
        if (v.op == 's')
            z.err = entries + up(x.err * v.c.magnitude() + x.norm * v.rad);
        if (v.op == '*') {
            Z tail = 0, right = 0;
            for (int k = 1; k <= order; ++k) {
                right += y.mass[order + 1 - k];
                addmul(tail, x.mass[k], right);
            }
            z.err = entries + up(tail + x.err * (y.norm + y.err) + x.norm * y.err);
        }
    }
    Vec r(dim);
    for (int i = 0; i < dim; ++i) {
        const FamilyNode &f = a[out[i]];
        Z sum = abs(step_num) * (f.err + f.mass[order]);
        for (int k = 0; k < order; ++k)
            for (int j = 0; j <= k / stride; ++j)
                sum += abs(step_den * (k + 1 - stride * j) * a[i].poly[k + 1][j] -
                           step_num * f.poly[k][j]);
        r[i] = ceil_div(sum, step_den);
    }
    return r;
}

void run_family(Graph &g, int count) {
    int stride, keep, limit, strict;
    if (!(std::cin >> stride >> keep >> limit >> strict) || stride < 1 || order > 240 || keep < 0 ||
        keep > order || limit < 0 || limit > order / stride || (strict != 0 && strict != 1))
        throw std::runtime_error("bad family parameters");
    Family a;
    a.reserve(g.size());
    for (size_t i = 0; i < g.size(); ++i)
        a.emplace_back(stride);
    Mat init(dim, Vec(order / stride + 1));
    Vec radius(dim);
    for (int i = 0; i < dim; ++i) {
        if (!(std::cin >> radius[i]) || radius[i] < 0)
            throw std::runtime_error("bad family radius");
        for (Z &x : init[i])
            if (!(std::cin >> x))
                throw std::runtime_error("bad family coefficient");
        g[i].extra.resize(order + 1);
    }
    std::cout << std::hex;
    for (int cell = 0; cell < count; ++cell) {
        family_predict(g, a, init, stride);
        Vec residual = family_defect(g, a, stride);
        for (int i = 0; i < dim; ++i) {
            for (Z &e : g[i].extra)
                e = 0;
            for (int k = 0; k <= order; ++k) {
                g[i].p[k] = a[i].poly[k][0];
                for (int j = 1; j <= k / stride; ++j)
                    g[i].extra[k - stride * j] += abs(a[i].poly[k][j]);
            }
        }
        for (int part = 0; part < pieces; ++part) {
            for (int i = 0; i < dim; ++i)
                radius[i] += ceil_div(residual[i], pieces);
            radius = propagate(jacobian(g, part), radius);
            if (*std::max_element(radius.begin(), radius.end()) >= guard && strict)
                throw std::runtime_error("family guard failed at cell " + std::to_string(cell));
        }
        Z r0 = *std::max_element(radius.begin(), radius.end());
        Z d0 = *std::max_element(residual.begin(), residual.end());
        if (!strict || cell % 12 == 11 || cell == count - 1) {
            std::cerr << cell + 1 << " " << int(mpz_sizeinbase(r0.get_mpz_t(), 2)) - int(bits)
                      << " " << int(mpz_sizeinbase(d0.get_mpz_t(), 2)) - int(bits) << "\n";
        }
        for (int i = 0; i < dim; ++i) {
            for (Z &x : init[i])
                x = 0;
            Z rem = 0;
            for (int k = 0; k <= order; ++k)
                for (int j = 0; j <= k / stride; ++j) {
                    const Z &u = a[i].poly[k][j];
                    init[i][j] += u;
                    if (k > keep || j > limit)
                        rem += abs(u);
                }
            if (strict) {
                std::cout << radius[i] << ' ' << residual[i] << ' ' << rem;
                for (int k = 0; k <= keep; ++k)
                    for (int j = 0; j <= std::min(limit, k / stride); ++j)
                        std::cout << ' ' << a[i].poly[k][j];
                std::cout << '\n';
            }
        }
    }
}
