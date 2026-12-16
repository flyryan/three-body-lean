module

public import ThreeBody.SpaceFlyoutCoulombImpactScaleRecovery

/-! # Encoding and bounding the aspect of a binary contact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}


/-- The angular factor is two along the spectator axis and minus one in
the plane perpendicular to that axis. -/
def aspect (y d : E) := 3*⟪y,d⟫^2/‖y‖^2-1

lemma aspect_bounds (hy : 0 < ‖y‖) (hd : ‖d‖=1) :
    -1 ≤ aspect y d ∧ aspect y d ≤ 2 := by
  have h := abs_real_inner_le_norm y d
  rw [hd,mul_one] at h
  have hs : ⟪y,d⟫^2 ≤ ‖y‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [aspect]
  constructor
  · linarith only [show 0 ≤ 3*⟪y,d⟫^2/‖y‖^2 by positivity]
  have hl := (div_le_iff₀ (pow_pos hy 2)).mpr
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3))
  linarith only [hl]

def contrast (M : Masses) (a : ℝ) := a/(1+ratioOf M)

/-- Exterior gravitational strength at the observation. -/
def ambient (ω I : ℝ) := exteriorFit ω I / I

lemma ambient_pos (hω : 0 < ω) (hx : 0 < a) : 0 < ambient ω a := by
  unfold ambient exteriorFit
  positivity

lemma Sight.normalized_tide (j : Sight M e D f τ d) :
    tide M (jacobi M f τ) d =
      ambient (√(marker M)) (inertiaAt M f τ) * contrast M (aspect (jacobi M f τ) d) := by
  have hy := j.radius_pos
  have ht := M.total_pos
  have hq := ratio_pos M
  have ho := outer_pos M
  rw [ambient,←j.binding_value,j.exterior_at,j.inertia,Detection.gravity,
    tide_eq hy j.unit,contrast,aspect]
  generalize 3*⟪jacobi M f τ,d⟫^2/‖jacobi M f τ‖^2-1 = u
  field_simp
  rw [←mass_ratio M]
  ring

lemma ratio_forced (hm : M.m₂=M.m₃) (hs : signature M=signature N) (he : marker M=marker N)
    (ha : a=2 ∨ a= -1) (hb : -1 ≤ b ∧ b ≤ 2) (hd : contrast M a=contrast N b) :
    ratioOf M=ratioOf N ∧ a=b := by
  have hp := ratio_pos M
  have hq := ratio_pos N
  rw [contrast,contrast,div_eq_div_iff (by positivity) (by positivity)] at hd
  have hr : ratioOf N ≤ ratioOf M := by
    rcases ha with rfl|rfl
    · nlinarith [hb.2]
    nlinarith [hb.1]
  have ht := le_antisymm (ratio_le hm hs he) hr
  rw [ht] at hd
  exact ⟨ht,mul_right_cancel₀ (by positivity : 1+ratioOf N≠0) hd⟩

lemma contrast_bounds (hm : M.m₂=M.m₃) (hs : signature M=signature N) (he : marker M=marker N)
    (hb : -1 ≤ b ∧ b ≤ 2) :
    contrast M (-1) ≤ contrast N b ∧ contrast N b ≤ contrast M 2 := by
  have hp := ratio_pos M
  have hq := ratio_pos N
  have hr := ratio_le hm hs he
  unfold contrast
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hb.1]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hb.2]

end Impact

end Tidal.LongRange

end ThreeBody.Space
