module

public import ThreeBody.SpatialMomentum
public import ThreeBody.SpatialHorizonFloor

/-! # A linear bound on the square root of inertia in physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

def scaleR (M : Masses) (p : Phase) := √(1 + inertia M p)

def shapeFactor (M : Masses) := 1 + √(3 / smallMass M)

lemma shape_pos (M : Masses) : 0 < shapeFactor M := by
  unfold shapeFactor
  positivity

lemma scale_pos (H : Valid M e p) : 0 < scaleR M p :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos H.inertia_nonneg)

lemma scale_perimeter (H : Valid M e p) : 1 + R p ≤ shapeFactor M * scaleR M p := by
  have hi := H.inertia_nonneg
  have hm := small_pos M
  have h₁ : 1 ≤ scaleR M p := Real.le_sqrt_of_sq_le (by linarith only [hi])
  have h₂ : R p ≤ √(3 / smallMass M) * scaleR M p := by
    rw [scaleR,← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [div_mul_eq_mul_div,le_div_iff₀' hm]
    linarith only [H.below]
  rw [shapeFactor,add_mul,one_mul]
  exact add_le_add h₁ h₂

def slopeR (M : Masses) (e d b : ℝ) := allowance M e d b * shapeFactor M

lemma slope_pos (M : Masses) (e b : ℝ) (hd : 0 < d) : 0 < slopeR M e d b :=
  mul_pos (allowance_pos M e b hd) (shape_pos M)

lemma size_scale (H : Valid M e p) (hc : 0 < vol p) (hd : 0 < d)
    (ho : Outside M d b p) : sizeSq p ≤ slopeR M e d b * scaleR M p := by
  rw [slopeR,mul_assoc]
  exact (H.size_bound hc hd ho).trans
    (mul_le_mul_of_nonneg_left (scale_perimeter H) (allowance_pos M e b hd).le)

theorem scale_bound (H : Run M e z) (hd : 0 < d) (ht : 0 ≤ t)
    (ho : ∀ u ∈ Icc 0 t, Outside M d b (z u)) (hb : clock M e z t ≤ T) :
    scaleR M (z t) ≤ scaleR M (z 0) + slopeR M e d b * T := by
  let A := slopeR M e d b
  have hc : Continuous (scaleR M) := (continuous_const.add (inertia_cont M)).sqrt
  have h : A * clock M e z 0 - scaleR M (z 0) ≤ A * clock M e z t - scaleR M (z t) := by
    apply (H.pieces t).compare le_rfl le_rfl ht
      ((continuousOn_const.mul H.clock_cont.continuousOn).sub
        (hc.comp H.full.cont).continuousOn)
    intro u hu hv
    have hi := (H.valid u).inertia_nonneg
    have hd' := ((H.clock_deriv u).const_mul A).sub
      (((H.inertia_rate hv).const_add 1).sqrt (by positivity))
    refine ⟨_,sub_nonneg.mpr ?_,hd'⟩
    apply (div_le_iff₀ (mul_pos two_pos (scale_pos (H.valid u)))).mpr
    have hr := (radial_bound (z u)).trans
      (size_scale (H.valid u) hv hd (ho u (Ioo_subset_Icc_self hu)))
    change 2*radial (z u)*tick M e (z u) ≤ A*tick M e (z u)*(2*scaleR M (z u))
    unfold A
    linarith only [mul_le_mul_of_nonneg_right hr (tick_nn M e (z u))]
  rw [clock_zero] at h
  unfold A at h
  linarith only [h,mul_le_mul_of_nonneg_left hb (slope_pos M e b hd).le]

end Horizon

end ThreeBody.Space
