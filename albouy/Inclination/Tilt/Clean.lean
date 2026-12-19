module

public import Tilt.Vanishing

/-! At a nonvanishing edge, regular coefficients inherit the bound on the derivative of R. -/
@[expose] public section
noncomputable section
namespace Tilt.Place

variable {F : Type} [Field F] {P : Place F} {D : Derivation ℤ F F}
  {a b : F} {n : ℤ}

structure Controlled (P : Place F) (D : Derivation ℤ F F) (n : ℤ) (a : F) : Prop where
  reg : P.Bound a 0
  der : P.Bound (D a) n

theorem Controlled.mul (ha : P.Controlled D n a) (hb : P.Controlled D n b) :
    P.Controlled D n (a*b) := by
  refine ⟨ha.reg.smul hb.reg,?_⟩
  rw [D.leibniz,smul_eq_mul,smul_eq_mul]
  exact (ha.reg.smul hb.der).add (hb.reg.smul ha.der)

theorem Controlled.add (ha : P.Controlled D n a) (hb : P.Controlled D n b) :
    P.Controlled D n (a+b) := by
  refine ⟨ha.reg.add hb.reg,?_⟩
  rw [map_add]
  exact ha.der.add hb.der

theorem Controlled.sq (ha : P.Controlled D n a) : P.Controlled D n (a^2) := by
  rw [_root_.sq]
  exact ha.mul ha

theorem Controlled.cube (ha : P.Controlled D n a) : P.Controlled D n (a^3) := by
  rw [pow_succ]
  exact ha.sq.mul ha

theorem Controlled.recip (ha : P.Controlled D n a) {x : P.k}
    (hb : P.At a 0 x) (hx : x ≠ 0) : P.Controlled D n a⁻¹ := by
  have h := hb.inv0 hx
  refine ⟨h.bound,?_⟩
  rw [D.leibniz_inv,smul_eq_mul]
  exact (h.pow0 2).neg.bound.smul ha.der

theorem Controlled.root (ha : P.Controlled D n (a^2)) {x : P.k}
    (hb : P.At a 0 x) (hx : x ≠ 0) : P.Controlled D n a := by
  obtain ⟨b,hb'⟩ := ha.der
  rw [_root_.sq,D.leibniz,smul_eq_mul,← two_mul,← mul_assoc] at hb'
  exact ⟨hb.bound,(hb'.divMul hb.two (mul_ne_zero (by norm_num) hx) (q:=n) (by omega)).bound⟩

end Tilt.Place

namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R : F} {i : Edge F} {n : ℤ}

theorem Clean.der_c (q : Clean P i) (g : Ground P) (t : Turning D R i) (k : Kills D ℝ)
    (hn : n ≤ 0) (hr : P.Bound R 0) (hd : P.Bound (D R) n) : P.Bound (D i.c) n := by
  have a : P.Controlled D n i.A := ⟨q.A,t.dA.symm ▸ q.B.weaken hn⟩
  have b : P.Controlled D n i.B := by
    obtain ⟨_,h⟩ := q.A
    exact ⟨q.B,t.dB.symm ▸ h.neg.bound.weaken hn⟩
  have r : P.Controlled D n R := ⟨hr,hd⟩
  obtain ⟨x,hx,ne⟩ := q.d
  have f := (r.mul a.sq).add b.sq
  rw [← t.sq] at f
  have w := (f.root hx ne).cube.recip (hx.pow0 3) (pow_ne_zero 3 ne)
  have μ : P.Controlled D n (-algebraMap ℝ F i.μ) :=
    ⟨(g.lift _).neg.bound,by rw [map_neg,k,neg_zero]; exact (P.zero _).bound⟩
  rw [Edge.c,Edge.weight,div_eq_mul_inv]
  exact ((μ.mul w).mul (a.mul b)).der

end Tilt
