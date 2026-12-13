/* Dyadic Newtonian Taylor coefficients for the (3,4,5) test and nearby inputs.
   This proposes coefficients. The Lean checker tests their residuals and
   propagates errors from the initial state. Build with C++17 and GMP. */
#include <algorithm>
#include <array>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using Poly = std::vector<Z>;
template <size_t K> using V = std::array<Z, K>;
template <size_t K> using Table = std::array<Poly, K>;
static constexpr int left[3] = {0, 1, 0}, right[3] = {1, 2, 2};
static constexpr unsigned mass[3] = {3, 4, 5};

static void shift(Z &a, unsigned k) {
  mpz_fdiv_q_2exp(a.get_mpz_t(), a.get_mpz_t(), k);
}
static void floor_q(Z &r, const Z &a, const Z &b) {
  mpz_fdiv_q(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
}
static inline void accum(Z &r, const Z &x, const Z &y) {
  mpz_addmul(r.get_mpz_t(), x.get_mpz_t(), y.get_mpz_t());
}
static void reserve(Table<9> &p, int n) {
  for (auto &a : p)
    a.resize(n + 1);
}
static void reserve(Table<3> &p, int n) {
  for (auto &a : p)
    a.resize(n + 1);
}
static void emit(const Poly &a, int n) {
  for (int j = 0; j <= n; ++j) {
    if (j)
      std::cout.put(' ');
    std::cout << a[j].get_str(16);
  }
  std::cout.put('\n');
}
static void load(V<9> &a) {
  for (auto &x : a) {
    std::string s;
    if (!(std::cin >> s) || x.set_str(s, 16))
      throw std::invalid_argument("integer");
  }
}

static void run(unsigned k, int n, unsigned hn, unsigned hd, unsigned quiet,
                bool custom) {
  if (k < 8 || k > 8192 || quiet > 8192 || n < 2 || n > 32768 || !hn || !hd)
    throw std::invalid_argument("step");
  V<9> q, v;
  load(q);
  load(v);
  V<3> mu;
  if (custom) {
    for (auto &m : mu) {
      std::string s;
      if (!(std::cin >> s) || m.set_str(s, 16) || m <= 0)
        throw std::invalid_argument("positive dyadic gravitational product");
    }
  }
  Table<9> p, x;
  Table<3> z, w;
  reserve(p, n);
  reserve(x, n);
  reserve(z, n);
  reserve(w, n);
  const Z a = Z(hn) * hn, den = (Z(hd) * hd) << (custom ? 2 * k : k);
  for (int i = 0; i < 9; ++i) {
    p[i][0] = q[i];
    p[i][1] = v[i] * hn;
    mpz_fdiv_q_ui(p[i][1].get_mpz_t(), p[i][1].get_mpz_t(), hd);
  }
  int lows = 0;
  V<9> acc;
  Z tmp, denom, sum, weighted, f;
  for (int r = 0; r <= n; ++r) {
    for (auto &v0 : acc)
      v0 = 0;
    for (int i = 0; i < 3; ++i) {
      int A = left[i], B = right[i];
      sum = 0;
      for (int j = 0; j < 3; ++j) {
        Poly &c = x[3 * i + j];
        c[r] = p[3 * B + j][r] - p[3 * A + j][r];
        for (int t = 0; t < (r + 1) / 2; ++t)
          accum(sum, c[t], c[r - t]);
      }
      sum <<= 1;
      if (!(r & 1))
        for (int j = 0; j < 3; ++j) {
          auto &c = x[3 * i + j][r / 2];
          accum(sum, c, c);
        }
      shift(sum, k);
      z[i][r] = sum;
      if (r == 0) {
        if (sum <= 0)
          throw std::runtime_error("lost pair separation");
        tmp = (Z(1) << (5 * k)) / (sum * sum * sum);
        mpz_sqrt(w[i][0].get_mpz_t(), tmp.get_mpz_t());
      } else {
        sum = 0;
        for (int t = 1; t <= r; ++t) {
          weighted = z[i][t] * (2 * r + t);
          accum(sum, weighted, w[i][r - t]);
        }
        denom = z[i][0] * (2 * r);
        sum = -sum;
        floor_q(w[i][r], sum, denom);
      }
      if (r <= n - 2) {
        for (int j = 0; j < 3; ++j) {
          f = 0;
          for (int t = 0; t <= r; ++t)
            accum(f, x[3 * i + j][t], w[i][r - t]);
          if (custom) {
            accum(acc[3 * A + j], f, mu[B]);
            mpz_submul(acc[3 * B + j].get_mpz_t(), f.get_mpz_t(), mu[A].get_mpz_t());
          } else {
            mpz_addmul_ui(acc[3 * A + j].get_mpz_t(), f.get_mpz_t(), mass[B]);
            mpz_submul_ui(acc[3 * B + j].get_mpz_t(), f.get_mpz_t(), mass[A]);
          }
        }
      }
    }
    if (quiet && r >= 12) {
      bool small = true;
      for (auto &y : p)
        small &= mpz_sizeinbase(y[r].get_mpz_t(), 2) <= quiet;
      for (auto &y : w)
        small &= mpz_sizeinbase(y[r].get_mpz_t(), 2) <= quiet;
      lows = small ? lows + 1 : 0;
      if (lows >= 3) {
        n = r;
        break;
      }
    }
    if (r <= n - 2) {
      denom = den * ((r + 1) * (r + 2));
      for (int j = 0; j < 9; ++j) {
        tmp = acc[j] * a;
        floor_q(p[j][r + 2], tmp, denom);
      }
    }
  }
  for (auto &c : p)
    emit(c, n);
  for (auto &c : w)
    emit(c, n);
  std::cout.flush();
}
int main(int argc, char **argv) {
  const bool custom = argc == 2 && std::string(argv[1]) == "--products";
  if (argc != 1 && !custom)
    return 2;
  std::ios_base::sync_with_stdio(false);
  std::cin.tie(nullptr);
  unsigned k, hn, hd, q;
  int n;
  while (std::cin >> k >> n >> hn >> hd >> q)
    run(k, n, hn, hd, q, custom);
  return 0;
}
