module

public import Tilt.Balance

/-! The shape ratio cannot vanish when the distinguished edge dominates c. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w a b c : F} {K : ℝ} {r t u : P.k} {m n : ℤ}

theorem Law.small_fast (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R m r) (nr : r ≠ 0) (hn : m < 2*s.e)
    (ha : P.At (a-b) (-3*n) u) (nu : u ≠ 0)
    (hc : P.At c (s.e-3*n) (u*(-1/((s.e:P.k)*s.u)))) (hm : 0 < m) : False := by
  have h := g.singular K s hr hn
  have e := (hc.exact_mul h (q:=m-s.e-3*n) (by omega)).eq ((s.d hr).three.exact_mul ha (by omega)) l.ratio
  have ne : (s.e:P.k) ≠ 0 := Int.cast_ne_zero.mpr s.pos.ne'
  have nm : (m:P.k) ≠ 0 := Int.cast_ne_zero.mpr hm.ne'
  have nh : (m:P.k)+2*s.e ≠ 0 := by exact_mod_cast (show m+2*s.e ≠ 0 by have := s.pos; omega)
  have nv := s.nz
  field_simp at e
  apply nh
  linear_combination -e

theorem Law.small_limit (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R (2*s.e) r) (ha : P.At (a-b) (-3*n) u) (nu : u ≠ 0)
    (hc : P.At c (s.e-3*n) (u*(-1/((s.e:P.k)*s.u)))) :
    r*((s.e:P.k)*s.u)^2 = -g.real K := by
  have he := s.pos
  have dd := (s.dd hr).shift (sub_self _)
  have h := dd.sub ((hr.down (m:=0) (by omega)).sub (g.lift K)).eight
  have e := (hc.mul0 h).eq ((s.d hr).three.exact_mul ha (by omega)) l.ratio
  have ne : (s.e:P.k) ≠ 0 := Int.cast_ne_zero.mpr he.ne'
  have nv := s.nz
  push_cast at e
  field_simp at e
  linear_combination -e/8

theorem Law.small_slow (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R m r) (hn : 2*s.e < m)
    (ha : P.At (a-b) (-3*n) u) (nu : u ≠ 0)
    (hc : P.At c (s.e-3*n) (u*(-1/((s.e:P.k)*s.u)))) : False := by
  have he := s.pos
  have h := ((s.dd hr).down (m:=0) (by omega)).sub
    ((hr.down (m:=0) (by omega)).sub (g.lift K)).eight
  have nz : 0 - 8*(0-g.real K) ≠ 0 := by simp [g.positive l]
  have nc := mul_ne_zero nu (div_ne_zero (neg_ne_zero.mpr one_ne_zero) s.rate_ne)
  exact (hc.mul0 h).ne_of_lt ((s.d hr).three.mul ha) (mul_ne_zero nc nz) (by omega) l.ratio

theorem Law.small_size (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R (2*s.e) r) (hw : P.At w (-3*s.e) t) (nt : t ≠ 0)
    (hb : P.At b (-3*s.e) 0) (h : r*((s.e:P.k)*s.u)^2 = -g.real K) : False := by
  have he := s.pos
  have xx := hr.two.exact_mul (s.dd hw) (q:=-3*s.e) (by omega)
  have yy := (s.d hr).exact_mul (s.d hw) (q:=-3*s.e) (by omega)
  have zz := ((g.lift K).eight.subLater hr.six (by omega)).smul hw
  have e := l.size_test xx yy zz hb
  push_cast at e
  apply mul_ne_zero (g.positive l) nt
  linear_combination (-1/10)*e + (9/5)*t*h

end Tilt
