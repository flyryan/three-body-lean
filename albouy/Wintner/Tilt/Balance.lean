module

public import Tilt.Residual

/-! Leading balances in the size equation. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w a b c : F} {K : ℝ} {r t β : P.k} {n p m : ℤ}

theorem Law.balance (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R n r) (hw : P.At w p t) (hn : n < 2*s.e)
    (hb : P.At b (n+p-2*s.e) β) :
    r*s.u^2*(p:P.k)*(2*(p:P.k)-2*s.e+n)*t + 8*β = 0 := by
  have he := s.pos
  have u := hr.two.exact_mul (s.dd hw) (q:=n+p-2*s.e) (by omega)
  have v := (s.d hr).exact_mul (s.d hw) (q:=n+p-2*s.e) (by omega)
  have y := ((g.lift K).eight.smul hw)
  have z := (hr.six.mul hw).down (m:=n+p-2*s.e) (by omega)
  have h₃ := ((y.down (m:=n+p-2*s.e) (by omega)).sub z).flip
    (sub_mul (8*algebraMap ℝ F K) (6*R) w).symm
  have eq := l.size_test u v h₃ hb
  linear_combination eq

theorem Law.no_pole (l : Law D R w K a b c) (g : Ground P) (s : P.Ram D)
    (hr : P.At R 0 r) (nr : r ≠ 0)
    (hw : P.At w p t) (nt : t ≠ 0) (hp : p < 0)
    (hb : P.At b m β) (hm : p-2*s.e < m) : False := by
  have he := s.pos
  have e := l.balance g s hr hw (by omega) (hb.down (by omega))
  rw [Int.cast_zero, add_zero, mul_zero, add_zero, ← mul_sub] at e
  have np : (p : P.k) ≠ 0 := Int.cast_ne_zero.mpr hp.ne
  have ne : (p : P.k) ≠ s.e := by exact_mod_cast (show p ≠ s.e by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero nr
    (pow_ne_zero _ s.nz)) np) (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne))) nt e

theorem Ground.singular (g : Ground P) (K : ℝ) (s : P.Ram D)
    (hr : P.At R n r) (hn : n < 2*s.e) :
    P.At (excess D R K) (n-2*s.e) ((n:P.k)*(n-s.e)*s.u^2*r) := by
  have ht := s.pos
  have e := (hr.down (m:=n-2*s.e) (by omega)).sub ((g.lift K).down (by omega))
  exact (s.dd hr).sub0 (e.eight.change (by ring))

omit [Algebra ℝ F] in
theorem Place.Ram.dd_ne (s : P.Ram D) (hn : n ≠ 0) (he : n ≠ s.e) (nr : r ≠ 0) :
    (n:P.k)*(n-s.e)*s.u^2*r ≠ 0 := by
  have h : (n:P.k) ≠ s.e := by exact_mod_cast he
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn)
    (sub_ne_zero.mpr h)) (pow_ne_zero _ s.nz)) nr

end Tilt
