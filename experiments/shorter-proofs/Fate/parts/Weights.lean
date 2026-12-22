/-!
## Bounds for the potential

Sundman's lower bound follows by summing the tangent inequality for
the reciprocal square root at the weighted mean squared distance.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tail
open Sundman Flyout

def monopole (M : Masses) := (M.G*M.total) * outerMass M * Real.sqrt (outerMass M)

lemma ν_pos (M : Masses) : 0 < outerMass M :=
  div_pos (mul_pos M.h₁ (add_pos M.h₂ M.h₃)) M.total_pos

lemma μ_pos (M : Masses) : 0 < innerMass M :=
  div_pos (mul_pos M.h₂ M.h₃) (add_pos M.h₂ M.h₃)

lemma excess (M : Masses) : outerMass M < weight M := by
  rw [weight,outerMass,mul_add,add_div,add_comm (_ / _) (M.m₂*M.m₃/M.total),add_assoc]
  exact lt_add_of_pos_left _ (div_pos (mul_pos M.h₂ M.h₃) M.total_pos)

lemma weight_pos (M : Masses) : 0 < weight M := (ν_pos M).trans (excess M)

lemma grow {x y k : ℝ} (hk : 0 < k) (hx : 0 < x) (h : x < y) :
    k*x*Real.sqrt x < k*y*Real.sqrt y :=
  mul_lt_mul (mul_lt_mul_of_pos_left h hk) (Real.sqrt_le_sqrt h.le)
    (Real.sqrt_pos.mpr hx) (mul_pos hk (hx.trans h)).le

lemma less (M : Masses) : monopole M < kappa M :=
  grow (mul_pos M.grav M.total_pos) (ν_pos M) (excess M)

private lemma tangent {a x u d : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hu : 0 < u) (hd : 0 < d) :
    a*(3*u*d^2-u^3*x^2) ≤ 2*d^3*(a/x) := by
  rw [←mul_div_assoc,le_div_iff₀ hx]
  linear_combination a * mul_nonneg (sq_nonneg (u*x-d)) (by positivity : 0 ≤ u*x+2*d)

lemma potential (M : Masses) {Q : Triple3} (h : Sundman.ordinary Q) (hi : 0 < M.spread Q) :
    kappa M ≤ Real.sqrt (M.spread Q)*M.binding Q := by
  let x := ‖Q.2.1-Q.1‖
  let y := ‖Q.2.2-Q.2.1‖
  let z := ‖Q.2.2-Q.1‖
  let a := M.m₁*M.m₂/M.total
  let b := M.m₂*M.m₃/M.total
  let c := M.m₁*M.m₃/M.total
  let d := Real.sqrt (M.spread Q)
  let u := Real.sqrt (weight M)
  have ht := M.total_pos
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have hu : 0 < u := Real.sqrt_pos.mpr (weight_pos M)
  have hd : 0 < d := Real.sqrt_pos.mpr hi
  have du : d^2 = M.spread Q := Real.sq_sqrt hi.le
  have wu : u^2 = weight M := Real.sq_sqrt (weight_pos M).le
  rw [ordinary_edges] at h
  have hx : 0 < x := norm_pos_iff.mpr h.1
  have hy : 0 < y := norm_pos_iff.mpr h.2.1
  have hz : 0 < z := norm_pos_iff.mpr (sub_ne_zero.mpr (sub_ne_zero.mp h.2.2).symm)
  have t : a*x^2+b*y^2+c*z^2 = d^2 := by
    rw [du,Masses.spread,Masses.relative]
    simp only [real_inner_self_eq_norm_sq]
    rfl
  have p : M.binding Q = M.G*M.total*(a/x+b/y+c/z) := by
    simp only [Masses.binding,a,b,c,x,y,z,div_eq_mul_inv]
    field_simp
  have e : u^3 ≤ d*(a/x+b/y+c/z) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*d^2 by positivity)
    have w : a+b+c = u^2 := wu.symm
    linear_combination
      tangent (a := a) (by unfold a; positivity) hx hu hd +
      tangent (a := b) (by unfold b; positivity) hy hu hd +
      tangent (a := c) (by unfold c; positivity) hz hu hd +
      u^3*t - 3*u*d^2*w
  rw [p,kappa]
  change M.G*M.total*weight M*u ≤ d*_
  calc
    _ = M.G*M.total*u^3 := by rw [←wu]; ring
    _ ≤ _ := by
      have q := mul_le_mul_of_nonneg_left e (mul_pos M.grav ht).le
      linarith only [q]

end ThreeBody.Space.Tail
end
end
