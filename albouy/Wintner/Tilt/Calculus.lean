module

public import Tilt.Model

/-! Local differentiation and integration rules, including fractional orders. -/
@[expose] public section
noncomputable section
namespace Tilt.Place

variable {F : Type} [Field F] {P : Place F} {D : Derivation ℤ F F}
  {x y : F} {a b : P.k} {n m : ℤ}

theorem At.flip (h : P.At x n a) (hx : x = y) : P.At y n a := hx ▸ h

theorem At.positive (h : P.At x 0 0) (g : P.At x n a) (ha : a ≠ 0) : 0 < n := by
  rcases (h.le g ha).eq_or_lt with rfl|e
  · exact (ha (g.unique h)).elim
  exact e

theorem At.posLead (h : P.At x 0 0) (hx : x ≠ 0) :
    ∃ n a, P.At x n a ∧ 0 < n ∧ a ≠ 0 := by
  obtain ⟨n,a,g,ha⟩ := P.lead hx
  exact ⟨n,a,g,h.positive g ha,ha⟩

theorem At.exact_div (h : P.At x n a) (g : P.At y m b) (hb : b ≠ 0) {q : ℤ}
    (he : n-m = q) : P.At (x/y) q (a/b) := (h.div g hb).shift he

theorem At.exact_mul (h : P.At x n a) (g : P.At y m b) {q : ℤ}
    (he : n+m = q) : P.At (x*y) q (a*b) := (h.mul g).shift he

theorem At.divzero (h : P.At x n 0) (g : P.At y m b) (hb : b ≠ 0) {q : ℤ}
    (he : n-m = q) : P.At (x/y) q 0 := (h.exact_div g hb he).change (zero_div _)

theorem At.sq (h : P.At x n a) : P.At (x^2) (2*n) (a^2) :=
  (h.pow 2).shift (by norm_num; ring)

theorem At.cube (h : P.At x n a) : P.At (x^3) (3*n) (a^3) :=
  (h.pow 3).shift (by norm_num; ring)

theorem At.sqNZ (h : P.At (x^2) 0 a) (ha : a ≠ 0) :
    ∃ b, P.At x 0 b ∧ b ≠ 0 := by
  obtain ⟨b,g,hb⟩ := h.boundPow
  exact ⟨b,g,fun e => ha (by rw [← hb,e]; ring)⟩

theorem At.mul_eq (h : P.At (x*y) n a) (g : P.At y m b) (hb : b ≠ 0) {q : ℤ}
    (he : n-m = q) : P.At x q (a/b) := (h.of_mul g hb).shift he

theorem Ram.lead_ne (s : P.Ram D) (hn : n ≠ 0) (ha : a ≠ 0) :
    (n : P.k)*s.u*a ≠ 0 := mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) s.nz) ha

theorem Ram.intBound (s : P.Ram D) (hx : P.At x 0 0)
    (hd : P.Bound (D x) m) : P.Bound x (m+s.e) := by
  by_cases e : x = 0
  · exact ((P.zero _).flip e.symm).bound
  obtain ⟨k,r,h,hk,hr⟩ := hx.posLead e
  obtain ⟨b,hb⟩ := hd
  have := hb.le (s.d h) (s.lead_ne hk.ne' hr)
  exact h.bound.weaken (by omega)

theorem Ram.int (s : P.Ram D) (hx : P.At x 0 0)
    (hd : P.At (D x) m a) (hn : m+s.e ≠ 0) :
    P.At x (m+s.e) (a/(((m+s.e:ℤ) : P.k)*s.u)) := by
  obtain ⟨b,hb⟩ := s.intBound hx hd.bound
  have e := ((s.d hb).shift (sub_eq_iff_eq_add.mpr rfl)).unique hd
  apply hb.change
  rw [eq_div_iff (mul_ne_zero (Int.cast_ne_zero.mpr hn) s.nz),mul_comm]
  exact e

theorem Ram.first (s : P.Ram D) (hx : P.At x 0 0) (hd : P.At (D x) 0 a) :
    P.At x s.e (a/(s.e*s.u)) := by
  simpa using s.int hx hd (by rw [zero_add]; exact s.pos.ne')

theorem Ram.rate_ne (s : P.Ram D) : (s.e : P.k)*s.u ≠ 0 :=
  mul_ne_zero (Int.cast_ne_zero.mpr s.pos.ne') s.nz

theorem Tangent.reg (s : P.Tangent D) (hx : P.At x 0 a) : P.Bound (D x) 0 :=
  (P.coeff (s.regular (hx.nonneg le_rfl))).bound

theorem Tangent.congr (s : P.Tangent D) (hx : P.At x 0 a)
    (hy : P.At y 0 a) (hd : P.At (D y) 0 b) : P.At (D x) 0 b := by
  have g := s.stable ((hx.sub hy).change (sub_self _))
  rw [map_sub] at g
  simpa only [sub_add_cancel] using g.zeroAdd hd

theorem At.scalar (h : P.At x n a) (k : ℕ) : P.At ((k : F)*x) n (k*a) :=
  (P.nat k).smul h

theorem At.eightThird (h : P.At x n a) : P.At (8*x/3) n (8*a/3) := by
  have ht : P.At (3:F) 0 3 := by simpa using P.nat 3
  exact h.eight.div0 ht (by norm_num)

theorem At.divMul (h : P.At (y*x) n a) (g : P.At y m b) (hb : b ≠ 0) {q : ℤ}
    (he : n-m = q) : P.At x q (a/b) := (h.flip (mul_comm _ _)).mul_eq g hb he

end Tilt.Place
