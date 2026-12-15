module

public import ThreeBody.SpaceFlyoutLinkCurvature

/-! # Mixed inverse-square estimate by real polarization -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open Newton.Transport (variation curvature)
variable {u v₀ w₀ u' x' y' : E}

lemma cross_estimate (h : ∀ w : E, |⟪variation x w - variation y w,w⟫| ≤ B*‖w‖^2)
    (w u : E) :
    2 * ⟪variation x w - variation y w,u⟫ ≤ B*(‖w‖^2+‖u‖^2) := by
  have hh := sub_le_sub (abs_le.mp (h (w+u))).2 (abs_le.mp (h (w-u))).1
  have hs (z : E) : variation z (w-u) = variation z w - variation z u := by
    rw [eq_sub_iff_add_eq,← Newton.Transport.variation_add,sub_add_cancel]
  rw [Newton.Transport.variation_add,Newton.Transport.variation_add,hs,hs,norm_add_sq_real,
    norm_sub_sq_real] at hh
  simp only [inner_sub_left,inner_add_left,inner_add_right,inner_sub_right,
    Scattering.symmetric x w u,Scattering.symmetric y w u] at hh ⊢
  linarith only [hh]

theorem sharp_tensor (hb : 0 < b) (hu : ∀ t ∈ Icc (0:ℝ) 1, b ≤ ‖line x y t‖)
    (w : E) : ‖variation x w - variation y w‖ ≤ (6*‖x-y‖/b^4) * ‖w‖ := by
  let z := variation x w - variation y w
  rcases (norm_nonneg w).eq_or_lt with hw|hw
  · rw [norm_eq_zero.mp hw.symm]
    simp [variation]
  rcases (norm_nonneg z).eq_or_lt with hz|hz
  · change ‖z‖ ≤ _
    rw [←hz]
    positivity
  have hh := cross_estimate (line_diag hb hu) (‖z‖ • w) (‖w‖ • z)
  rw [Newton.Transport.variation_smul,Newton.Transport.variation_smul,← smul_sub,
    real_inner_smul_left,real_inner_smul_right,
    show variation x w - variation y w = z from rfl,real_inner_self_eq_norm_sq,
    norm_smul_of_nonneg hz.le,norm_smul_of_nonneg hw.le] at hh
  change ‖z‖ ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖z‖*‖w‖*‖z‖ by positivity)
  linarith only [hh]

end Slow

end Shooting
end Tidal

end ThreeBody.Space
