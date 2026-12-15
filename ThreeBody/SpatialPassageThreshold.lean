module

public import ThreeBody.SpatialPassageProjection

/-! # Minimum angular momentum for two limiting speeds -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Beyond (ratio combined)
variable {X Y : ℝ → E} (g : Comparison M f X Y W T)
include g

lemma circle_projection (h : Circle X W) (t : ℝ) :
    ⟪moment (X t) (Y t),W⟫^2 = gm M * ‖X t‖ * ‖W‖^2 := by
  rw [determinant,orthogonal g h,real_inner_comm W (Y t),normal_speed g h,
    real_inner_comm W (X t),h.2,balance g h]
  have hp := (g.law.clear t).ne'
  field_simp
  ring

lemma lower_radius (hr : ∀ᶠ t in atTop, r ≤ ‖pair (f t)‖) : r ≤ ‖X 0‖ := by
  have hs : Tendsto (fun n : ℕ => n • T) atTop atTop := by
    simp only [nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const g.law.duration
  exact ge_of_tendsto (at_periods (Z:=X) (fun t => (g.law.cycle t).1)
    g.law.duration g.position).norm (hs.eventually hr)

/-- A quantitative obstruction which uses only a lower bound on the eventual
binary separation and the total angular momentum per outer reduced mass. -/
theorem threshold (hk : ∀ᶠ t in atTop, combined M f t = A)
    (hr : ∀ᶠ t in atTop, r ≤ ‖pair (f t)‖) (hc : Circle X W) :
    ratio M ^ 2 * gm M * r ≤ ‖A‖^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm A W) 2
  rw [sq_abs,projection g hk,mul_pow,circle_projection g hc,mul_pow] at he
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos g.leaving)
  calc
    _ ≤ ratio M ^ 2 * gm M * ‖X 0‖ * ‖W‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lower_radius g hr)
        (mul_nonneg (sq_nonneg _) (gm_pos M).le)) (sq_nonneg _)
    _ ≤ _ := by simpa only [mul_assoc] using he

theorem obstructs (hk : ∀ᶠ t in atTop, combined M f t = A)
    (hr : ∀ᶠ t in atTop, r ≤ ‖pair (f t)‖)
    (h : ‖A‖^2 < ratio M ^ 2 * gm M * r) :
    ¬ (speedLimit f .AB ∧ speedLimit f .AC) ∧ ¬ Individual.Listed f :=
  ⟨fun hs => h.not_ge (threshold g hk hr ((two_limits g).mp hs)),
    fun hs => h.not_ge (threshold g hk hr ((listed_iff g).mp hs))⟩

end Tidal.Passage

end ThreeBody.Space
