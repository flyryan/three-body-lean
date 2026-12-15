module

public import ThreeBody.SpaceFlyoutDepartLimits

/-! # Curvature of a spatial pair under a small torque -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- The pair separation as a scalar function of ordinary time. -/
def lengthAt (f : ℝ → Triple3) (t : ℝ) := innerRadius (f t)

def curve (M : Masses) (P Z : Triple3) :=
  ‖spin P Z‖^2/innerRadius P^3 - gm M/innerRadius P^2 +
    Early.outward (pair P) (Bounds.field M P)

lemma length_rate (h : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (lengthAt f) (Early.outward (pair (f t)) (pair (deriv f t))) t :=
  Newton.Transport.length_deriv (pair_deriv (h.regular ho).2.1.hasDerivAt)
    (norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1)

lemma curve_rate (H : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (deriv (lengthAt f)) (curve M (f t) (deriv f t)) t := by
  have h := H.laws _ ht
  have hr : 0 < ‖pair (f t)‖ := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  obtain ⟨_,hx,ha⟩ := h.regular ho
  have hd := pair_deriv hx.hasDerivAt
  have hv := pair_deriv ha
  rw [Bounds.relative] at hv
  have hp : HasDerivAt (fun u => Early.outward (pair (f u)) (pair (deriv f u)))
      (curve M (f t) (deriv f t)) t := by
    convert! (hd.inner ℝ hv).div (length_rate h ho) hr.ne' using 1
    simp only [lengthAt,curve,innerRadius,spin,moment_norm,Early.outward,
      inner_sub_right,real_inner_smul_right,pull,real_inner_self_eq_norm_sq]
    field_simp
    ring
  apply hp.congr_of_eventuallyEq
  filter_upwards [H.near ht,Sundman.ordinary_near h.cont ho] with u hu ho'
  exact (length_rate hu ho').deriv

lemma curve_le (hr : 0 < innerRadius P) (hb : innerRadius P ≤ L)
    (hj : 2*‖spin P Z‖^2 ≤ gm M*innerRadius P)
    (ha : ‖Bounds.field M P‖ ≤ gm M/(4*L^2)) :
    curve M P Z ≤ -(gm M/(4*L^2)) := by
  have hg := gm_pos M
  have hi : ‖spin P Z‖^2/innerRadius P^3 ≤ gm M/(2*innerRadius P^2) := by
    field_simp
    linarith only [hj]
  have hh := div_le_div_of_nonneg_left hg.le (sq_pos_of_pos hr)
    (pow_le_pow_left₀ hr.le hb 2)
  have hv := (le_abs_self _).trans ((Early.projection _ _ hr).trans ha)
  unfold curve
  rw [div_mul_eq_div_div_swap] at hi hv ⊢
  linarith only [hi,hh,hv]

end BoundedPair
end Tidal

end ThreeBody.Space
