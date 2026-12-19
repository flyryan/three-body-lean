module

public import Tilt.Calculus
public import Tilt.Coordinates

/-! Reduction of the three tensor entries and the equations at a place. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place

variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w a b c : F} {K : ℝ} {i j k : Edge F} {x y z d : P.k} {m n : ℤ}

structure Ground (P : Place F) where
  real : ℝ →+* P.k
  lift : ∀ x, P.At (algebraMap ℝ F x) 0 (real x)

theorem Ground.nz (g : Ground P) {x : ℝ} (hx : x ≠ 0) : g.real x ≠ 0 :=
  (map_ne_zero g.real).mpr hx

theorem Ground.high (g : Ground P) (s : Law D R w K a b c) : g.real K ≠ 1 :=
  fun e => s.high.ne' (g.real.injective (e.trans (map_one _).symm))

theorem Ground.positive (g : Ground P) (s : Law D R w K a b c) : g.real K ≠ 0 :=
  g.nz (zero_lt_one.trans s.high).ne'

theorem Law.product (s : Law D R w K a b c) :
    w * (D (D R) - 8*(R-algebraMap ℝ F K)) = 8*(a-b) := by
  rw [s.curve,add_sub_cancel_left,mul_div_cancel₀ _ s.wn]

theorem Law.ratio (s : Law D R w K a b c) :
    c * (D (D R) - 8*(R-algebraMap ℝ F K)) = 3*D R*(a-b) := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap ℝ F).injective).mp inferInstance
  rw [s.curve,add_sub_cancel_left]
  have nw := s.wn
  field_simp
  linear_combination -3*(a-b) * s.spin

theorem Ground.pole (g : Ground P) (K : ℝ)
    (hx : P.At R 0 x) (h : P.At (D (D R)) m y) (hm : m < 0) :
    P.At (D (D R) - 8*(R-algebraMap ℝ F K)) m y := by
  exact h.subLater (hx.sub (g.lift K)).eight hm

theorem Law.eq₂ (s : Law D R w K a b c)
    (ha : P.At (a-b) n x) (h : P.At (D (D R) - 8*(R-algebraMap ℝ F K)) m y)
    (hy : y ≠ 0) {q : ℤ} (he : n-m=q) :
    P.At w q (8*x/y) := (ha.eight.flip s.product.symm).mul_eq h hy he

theorem Law.eq₁ (s : Law D R w K a b c)
    (hc : P.At c n x) (h : P.At (D R) m y)
    (hy : y ≠ 0) {q : ℤ} (he : n-m=q) :
    P.At w q (8*x/3/y) := (hc.eightThird.flip s.spin.symm).mul_eq h hy he

theorem Law.size_test (s : Law D R w K a b c) {t : ℤ} {v : P.k}
    (h₁ : P.At (2*R*D (D w)) t x) (h₂ : P.At (D R*D w) t y)
    (h₃ : P.At ((8*algebraMap ℝ F K - 6*R)*w) t z)
    (h₄ : P.At b t v) : x+y+z+8*v=0 :=
  (((h₁.add h₂).add h₃).add h₄.eight).eq (P.zero _) s.size

theorem Turning.norm_at (s : Turning D R i) (g : Ground P)
    (ha : P.At i.A 0 x) (hb : P.At i.B 0 y) :
    x^2+y^2=g.real i.L :=
  ((ha.pow0 2).add (hb.pow0 2)).eq (g.lift _) s.norm

theorem Turning.sq_at (s : Turning D R i)
    (ha : P.At i.A 0 x) (hb : P.At i.B 0 y) (hr : P.At R 0 z) :
    P.At (i.d^2) 0 (z*x^2+y^2) := ((hr.smul (ha.pow0 2)).add (hb.pow0 2)).flip s.sq.symm

theorem Ground.weight (g : Ground P) (hd : P.At i.d n d) (nd : d ≠ 0) :
    P.At i.weight (-3*n) (-g.real i.μ / d^3) :=
  (g.lift i.μ).neg.exact_div hd.cube (pow_ne_zero _ nd) (by omega)

structure Row (P : Place F) (i : Edge F) (n : ℤ) (x y z : P.k) : Prop where
  a : P.At i.a n x
  b : P.At i.b n y
  c : P.At i.c n z

def Quiet (P : Place F) (i : Edge F) (n : ℤ) := Row P i n 0 0 0

theorem Row.down (h : Row P i n x y z) (hm : m < n) : Quiet P i m :=
  ⟨h.a.down hm,h.b.down hm,h.c.down hm⟩

theorem Ground.row (g : Ground P)
    (ha : P.At i.A m x) (hb : P.At i.B m y) (hd : P.At i.d n d) (nd : d ≠ 0) :
    Row P i (2*m-3*n) (-g.real i.μ/d^3 * x^2) (-g.real i.μ/d^3 * y^2)
      (-g.real i.μ/d^3*(x*y)) :=
  ⟨(g.weight hd nd).exact_mul ha.sq (by omega), (g.weight hd nd).exact_mul hb.sq (by omega),
    (g.weight hd nd).exact_mul (ha.mul hb) (by omega)⟩

theorem Ground.reg_row (g : Ground P)
    (ha : P.At i.A 0 x) (hb : P.At i.B 0 y) (hd : P.At i.d 0 d) (nd : d ≠ 0) :
    Row P i 0 (-g.real i.μ/d^3 * x^2) (-g.real i.μ/d^3 * y^2)
      (-g.real i.μ/d^3*(x*y)) := by
  simpa using g.row ha hb hd nd

theorem Pair.dot_ne (h : Pair i j) (g : Ground P)
    (ha : P.At i.A 0 x) (hb : P.At i.B 0 y) (hc : P.At j.A 0 z) (hd : P.At j.B 0 d) :
    x*z+y*d ≠ 0 := by
  obtain ⟨u,hu,eu⟩ := h.dot
  rw [((ha.smul hc).add (hb.smul hd)).eq (g.lift u) eu]
  exact g.nz hu

theorem Pair.det_ne (h : Pair i j) (g : Ground P)
    (ha : P.At i.A 0 x) (hb : P.At i.B 0 y) (hc : P.At j.A 0 z) (hd : P.At j.B 0 d) :
    x*d-y*z ≠ 0 := by
  obtain ⟨u,hu,eu⟩ := h.det
  rw [((ha.smul hd).sub (hb.smul hc)).eq (g.lift u) eu]
  exact g.nz hu

theorem Pair.reg (h : Pair i j) (t : Turning D R i) (g : Ground P)
    (ha : P.At i.A 0 x) (hb : P.At i.B 0 y) : P.Bound j.A 0 ∧ P.Bound j.B 0 := by
  obtain ⟨a,b,-,e,f⟩ := h.coord t
  exact ⟨(((g.lift a).smul ha).sub ((g.lift b).smul hb)).flip e.symm |>.bound,
    (((g.lift b).smul ha).add ((g.lift a).smul hb)).flip f.symm |>.bound⟩

end Tilt
