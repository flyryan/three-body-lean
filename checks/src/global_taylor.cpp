// A dyadic polynomial predictor and rigorous residual check for a polynomial DAG.
// All integer products, divisions and inequalities affecting the proof use GMP.
// Inputs come from global_taylor.py. See docs/drafts/global_enclosures.md.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Z = mpz_class;
using Vec = std::vector<Z>;
using Mat = std::vector<Vec>;
unsigned bits;
Z unit;
int order, dim, pieces;
Z step_num, step_den, guard;

Z ceil_div(const Z &n, const Z &d) {
    Z y;
    mpz_cdiv_q(y.get_mpz_t(), n.get_mpz_t(), d.get_mpz_t());
    return y;
}
Z down(const Z &x) { return x >> bits; }
Z up(const Z &x) { return -((-x) >> bits); }
void addmul(Z &x, const Z &a, const Z &b) {
    mpz_addmul(x.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
}
struct Box {
    Z lo, hi;
    Z magnitude() const { return std::max(Z(-lo), hi); }
    Box operator+(const Box &b) const { return {lo + b.lo, hi + b.hi}; }
    Box operator*(const Box &b) const {
        if ((lo == 0 && hi == 0) || (b.lo == 0 && b.hi == 0))
            return {};
        Z a0 = lo * b.lo, a1 = lo * b.hi, a2 = hi * b.lo, a3 = hi * b.hi;
        return {down(std::min({a0, a1, a2, a3})), up(std::max({a0, a1, a2, a3}))};
    }
};
using Boxes = std::vector<Box>;
struct Node {
    char op;
    int i = 0, j = 0;
    Box c;
    Vec p;
    Vec extra; // enclosure of nonconstant parameter terms, empty for one IVP
    Z norm, err, mid, rad;
    Node() : p(order + 1) {}
    void split() {
        mid = (c.lo + c.hi) >> 1;
        rad = c.hi - mid;
    }
};
using Graph = std::vector<Node>;
std::vector<int> out;

// The predictor need not solve the ODE. Its full residual is checked below.
void predict(Graph &g, const Vec &center, int fixed = 0) {
    for (int k = 0; k <= order; ++k) {
        for (Node &v : g) {
            Z &z = v.p[k];
            const Node &x = g[v.i];
            const Node &y = g[v.j];
            switch (v.op) {
            case 'i':
                if (!k)
                    z = center[v.i];
                break;
            case 'c':
                z = k ? Z(0) : v.mid;
                break;
            case '+':
                z = x.p[k] + y.p[k];
                break;
            case 's':
                z = down(x.p[k] * v.mid);
                break;
            case '*':
                z = 0;
                for (int j = 0; j <= k; ++j)
                    addmul(z, x.p[j], y.p[k - j]);
                z >>= bits;
                break;
            default:
                throw std::runtime_error("unknown operation");
            }
        }
        if (k < order)
            for (int i = fixed; i < dim; ++i)
                g[i].p[k + 1] = (step_num * g[out[i]].p[k]) / ((k + 1) * step_den);
    }
}

// err bounds the l1 norm of the error of each node evaluated on P, in ulps.
Vec defect(Graph &g) {
    for (Node &v : g) {
        const Node &x = g[v.i];
        const Node &y = g[v.j];
        v.norm = 0;
        for (const Z &t : v.p)
            v.norm += abs(t);
        if (v.op == 'i')
            v.err = 0;
        if (v.op == 'c')
            v.err = v.rad;
        if (v.op == '+')
            v.err = x.err + y.err;
        if (v.op == 's') {
            v.err = order + 1 + up(x.err * v.c.magnitude() + x.norm * v.rad);
        }
        if (v.op == '*') {
            Z tail = 0, suffix = 0;
            for (int k = 1; k <= order; ++k) {
                suffix += abs(y.p[order + 1 - k]);
                addmul(tail, abs(x.p[k]), suffix);
            }
            v.err = order + 1 + up(tail + x.err * (y.norm + y.err) + x.norm * y.err);
        }
    }
    Vec r(dim);
    for (int i = 0; i < dim; ++i) {
        const Node &v = g[out[i]];
        Z sum = abs(step_num) * (v.err + abs(v.p[order]));
        for (int k = 0; k < order; ++k)
            sum += abs(step_den * (k + 1) * g[i].p[k + 1] - step_num * v.p[k]);
        r[i] = ceil_div(sum, step_den);
    }
    return r;
}

// Interval AD bound for |step * DF|/pieces in a guard around P.
Mat jacobian(const Graph &g, int part, Vec *magnitudes = nullptr) {
    Box z{(unit * part) / pieces, ceil_div(unit * (part + 1), pieces)};
    Boxes b(g.size());
    std::vector<Boxes> D(g.size(), Boxes(dim));
    for (size_t a = 0; a < g.size(); ++a) {
        const Node &v = g[a];
        int i = v.i, j = v.j;
        if (v.op == 'i') {
            Box t{v.p[order], v.p[order]};
            if (v.extra.empty()) {
                for (int k = order - 1; k >= 0; --k)
                    t = t * z + Box{v.p[k], v.p[k]};
            } else {
                t = Box{};
                for (int k = order; k >= 0; --k)
                    t = t * z + Box{v.p[k] - v.extra[k], v.p[k] + v.extra[k]};
            }
            b[a] = {t.lo - guard, t.hi + guard};
            D[a][i] = {unit, unit};
        } else if (v.op == 'c') {
            b[a] = v.c;
        } else if (v.op == '+') {
            b[a] = b[i] + b[j];
            for (int d = 0; d < dim; ++d)
                D[a][d] = D[i][d] + D[j][d];
        } else if (v.op == 's') {
            b[a] = b[i] * v.c;
            for (int d = 0; d < dim; ++d)
                D[a][d] = D[i][d] * v.c;
        } else if (v.op == '*') {
            b[a] = b[i] * b[j];
            for (int d = 0; d < dim; ++d)
                D[a][d] = D[i][d] * b[j] + D[j][d] * b[i];
        }
    }
    if (magnitudes) {
        magnitudes->clear();
        for (const Box &v : b)
            magnitudes->push_back(v.magnitude());
    }
    Mat A(dim, Vec(dim));
    for (int i = 0; i < dim; ++i)
        for (int j = 0; j < dim; ++j)
            A[i][j] = ceil_div(abs(step_num) * D[out[i]][j].magnitude(), step_den * pieces);
    return A;
}

// Nonnegative matrix exponential applied to a nonnegative vector. Truncate at
// degree k and add a uniform geometric tail with ratio ||A||_inf/(k+1).
Vec propagate(const Mat &A, Vec r) {
    Z norm = 0;
    for (const Vec &row : A) {
        Z sum = 0;
        for (const Z &v : row)
            sum += v;
        norm = std::max(norm, sum);
    }
    Vec term = r;
    for (int k = 1; k <= 64; ++k) {
        Vec next(dim);
        for (int i = 0; i < dim; ++i) {
            for (int j = 0; j < dim; ++j)
                addmul(next[i], A[i][j], term[j]);
            next[i] = ceil_div(next[i], unit * k);
            r[i] += next[i];
        }
        term.swap(next);
        if (k >= 16 && 2 * norm < unit * (k + 1)) {
            Z tail =
                ceil_div(*std::max_element(term.begin(), term.end()) * norm, unit * (k + 1) - norm);
            for (Z &v : r)
                v += tail;
            return r;
        }
        // Large row sums often reflect very different scales, for example
        // a reciprocal gap beside an ordinary length. Check a positive
        // componentwise majorant w >= term and A w/(k+1) <= w/2. The
        // remaining tail is then bounded by w, with no floating eigensolve.
        if (k >= 16 && k % 8 == 0) {
            Vec w = term;
            for (int attempt = 0; attempt < 4; ++attempt) {
                Vec z = w;
                bool valid = true;
                for (int i = 0; i < dim; ++i) {
                    Z s = 0;
                    for (int j = 0; j < dim; ++j)
                        addmul(s, A[i][j], w[j]);
                    if (2 * s > unit * (k + 1) * w[i]) {
                        valid = false;
                        z[i] = ceil_div(3 * s, unit * (k + 1));
                    }
                }
                if (valid) {
                    for (int i = 0; i < dim; ++i)
                        r[i] += w[i];
                    return r;
                }
                w.swap(z);
            }
        }
    }
    throw std::runtime_error("Jacobian bound too large, decrease step");
}

void read_box(Box &v) {
    if (!(std::cin >> v.lo >> v.hi) || v.hi < v.lo)
        throw std::runtime_error("invalid interval");
}
#include "global_family.hpp"
#include "global_variations.hpp"
#include "quadratic_transport.hpp"
#include "cell_budget.hpp"
#include "pole_series.hpp"
#include "lineup.hpp"

void run(const std::string &mode) {
    int nodes, count, guard_bits;
    if (!(std::cin >> dim >> nodes >> bits >> order >> pieces >> count >> guard_bits >> step_num >>
          step_den) ||
        dim < 1 || dim > 512 || nodes < dim || nodes > 100000 || bits < 32 || bits > 65536 ||
        order < 1 || order > 2048 || pieces < 1 || pieces > 256 || count < 1 || guard_bits < 0 ||
        unsigned(guard_bits) > bits || step_num == 0 || step_den <= 0)
        throw std::runtime_error("invalid solver options");
    unit = Z(1) << bits;
    guard = unit >> guard_bits;
    Graph g(nodes);
    for (int k = 0; k < nodes; ++k) {
        Node &v = g[k];
        std::cin >> v.op;
        if (k < dim) {
            if (v.op != 'i')
                throw std::runtime_error("missing input node");
            v.i = k;
        } else {
            if (v.op == 'i')
                throw std::runtime_error("unexpected input node");
            if (v.op != 'c')
                std::cin >> v.i;
            if (v.op == '*' || v.op == '+')
                std::cin >> v.j;
            if (v.op == 's' || v.op == 'c') {
                read_box(v.c);
                v.split();
            }
            if (!std::cin || v.i < 0 || v.j < 0 || v.i >= k || v.j >= k)
                throw std::runtime_error("invalid graph input");
        }
    }
    out.resize(dim);
    for (int &i : out)
        if (!(std::cin >> i) || i < 0 || i >= nodes)
            throw std::runtime_error("invalid field index");
    if (mode == "lineup_transport") {
        lineup::transported(g, count);
        return;
    }
    if (mode == "lineup" || mode == "lineup_guess") {
        lineup::run(g, count, mode == "lineup");
        return;
    }
    if (mode == "pole") {
        run_pole(g);
        return;
    }
    if (mode == "family") {
        run_family(g, count);
        return;
    }
    if (mode == "variation" || mode == "affine") {
        run_variation(g, count, mode == "affine");
        return;
    }
    if (mode == "priced") {
        cellbudget::run_priced(g, count);
        return;
    }
    if (mode == "norms") {
        cellbudget::run_bounds(g, count);
        return;
    }
    if (mode == "quadratic") {
        quadratic::run_models(g, count);
        return;
    }
    if (mode == "signed") {
        run_signed(g, count);
        return;
    }
    if (!mode.empty() && mode != "proposal")
        throw std::runtime_error("bad mode");
    Vec center(dim), radius(dim);
    for (int i = 0; i < dim; ++i) {
        Box b;
        read_box(b);
        center[i] = (b.lo + b.hi) >> 1;
        radius[i] = b.hi - center[i];
    }
    std::cout << std::hex;
    // An unverified Newton proposal only. This format never returns step
    // coefficients, error radii or a certificate.
    if (mode == "proposal") {
        for (int cell = 0; cell < count; ++cell) {
            predict(g, center);
            for (int i = 0; i < dim; ++i) {
                center[i] = 0;
                for (const Z &a : g[i].p)
                    center[i] += a;
            }
        }
        std::cout << "proposal";
        for (const Z &z : center)
            std::cout << " " << z;
        std::cout << '\n';
        return;
    }
    for (int cell = 0; cell < count; ++cell) {
        predict(g, center);
        Vec r = defect(g);
        for (int part = 0; part < pieces; ++part) {
            for (int i = 0; i < dim; ++i)
                radius[i] += ceil_div(r[i], pieces);
            radius = propagate(jacobian(g, part), radius);
            if (*std::max_element(radius.begin(), radius.end()) >= guard)
                throw std::runtime_error("guard failed at cell " + std::to_string(cell) +
                                         ", increase order or bits, or reduce step");
        }
        for (int i = 0; i < dim; ++i) {
            std::cout << radius[i] << ' ' << r[i];
            center[i] = 0;
            for (const Z &a : g[i].p) {
                center[i] += a;
                std::cout << ' ' << a;
            }
            std::cout << '\n';
        }
    }
}
} // namespace
int main(int argc, char **argv) {
    try {
        run(argc > 1 ? argv[1] : "");
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
    return 0;
}
