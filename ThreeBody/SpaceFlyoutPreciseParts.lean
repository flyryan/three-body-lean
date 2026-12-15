module

public import ThreeBody.SpaceFlyoutPreciseResponse

/-! # Uniform integration of a weighted primitive on a regularized orbit -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {U W : ℝ → X}

lemma window_estimate (hR : 0 < R) (hr : 0 ≤ r) (hs : 99/100 ≤ a)
    (hc : 0 ≤ c) (u w z : X) (hz : ‖z‖ ≤ d) (he : ‖R^3 • u - w‖ ≤ c*r) :
    ‖u-((R^3)⁻¹ • w + (-(3*R^2*(a*r))/(R^3)^2) • z)‖ ≤
      -(d * (-(3*R^2*(a*r))/(R^3)^2) + (c/(99/50)) * (-(2*R*(a*r))/(R^2)^2)) := by
  have ha : 0 < a := by linarith only [hs]
  let m := (3*R^2*(a*r))/(R^3)^2
  have hm : 0 ≤ m := by unfold m;positivity
  rw [show u-((R^3)⁻¹ • w + (-(3*R^2*(a*r))/(R^3)^2) • z) =
      (R^3)⁻¹ • (R^3 • u-w) + m • z by
    rw [smul_sub,inv_smul_smul₀ (pow_ne_zero _ hR.ne'),neg_div,neg_smul]
    unfold m; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul_of_nonneg (by positivity),norm_smul_of_nonneg hm]
  apply (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left hz hm)).trans
  rw [neg_div,neg_div,mul_neg,mul_neg,neg_add,neg_neg,neg_neg,add_comm, mul_comm m]
  apply add_le_add le_rfl
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hc hr)]

/-- For α'=r and R'≥.99r, integrate R³ U' = W'+ O(c r) over the
entire interval. An upper bound on the primitive alone suffices. -/
lemma by_parts (hc : 0 ≤ c)
    (hW : ∀ s ≥ 0, ‖W s‖ ≤ d)
    (h : ∀ s ≥ 0, ∃ u w, HasDerivAt U u s ∧ HasDerivAt W w s ∧
      ‖Moments.track F s^3 • u - w‖ ≤ c*F.radius s)
    (hs : 0 ≤ s) :
    ‖U s-U 0‖ ≤ 2*d/500^3+c/495000 := by
  let Y := fun v => (Moments.track F v^3)⁻¹ • W v
  let Z := fun v => d*(Moments.track F v^3)⁻¹ + (c/(99/50))*(Moments.track F v^2)⁻¹
  have h₀ (v : ℝ) (hv : 0 ≤ v) : ‖Y v‖ ≤ d*(Moments.track F v^3)⁻¹ := by
    have hp := track_pos F hv
    unfold Y
    rw [norm_smul_of_nonneg (by positivity),mul_comm d]
    exact mul_le_mul_of_nonneg_left (hW v hv) (by positivity)
  have he : ‖(U s-Y s)-(U 0-Y 0)‖ ≤ Z 0-Z s := by
    apply displacement (m:=fun t => U t-Y t) hs
    intro v hv
    obtain ⟨u,w,hu,hw,her⟩ := h v hv.1
    have ht := track_pos F hv.1
    have ha := track_deriv F hv.1
    have h₃ := (ha.pow 3).inv (pow_ne_zero _ ht.ne')
    have h₂ := (ha.pow 2).inv (pow_ne_zero _ ht.ne')
    refine ⟨_,_,hu.sub (h₃.smul hw),(h₃.const_mul d).add (h₂.const_mul _),?_⟩
    have ha' : 99/100 ≤ radialSpeed mass F.f (F.α v) := by
      linarith only [(pace_control F hv.1).1,F.trial.fast]
    simpa using window_estimate ht (F.size hv.1).1 ha' hc u w _ (hW v hv.1) her
  have hu := h₀ 0 le_rfl
  have hv := h₀ s hs
  rw [show U s-U 0 = (U s-Y s)-(U 0-Y 0)+(Y s-Y 0) by abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add he (norm_sub_le _ _)).trans
  have hZ : 0 ≤ c/(99/50)*(Moments.track F s^2)⁻¹ := by positivity
  unfold Z
  rw [track_zero] at hu ⊢
  linarith only [hu,hv,hZ]

end Tidal.Shooting.Precise

end ThreeBody.Space
