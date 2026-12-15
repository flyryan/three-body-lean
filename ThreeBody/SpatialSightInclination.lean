module

public import ThreeBody.SpatialSightCriterion

/-! # A lower bound for the projection into the orbital plane -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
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

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
open ThreeBody.Space.Tidal.Passage (initialSpin Reading Witness Measured)
variable {j : ℝ}

lemma projected (hw : 0 < ‖W‖) (hj : j ≤ ‖x‖)
    (hl : ⟪A,W⟫ = ratio M * ⟪x,W⟫) (hk : ‖A‖ ≤ ratio M*j/10) :
    99/100 * ‖x‖ ≤ ‖moment (unitEdge W) x‖ := by
  have ha : ⟪A,unitEdge W⟫ = ratio M * ⟪unitEdge W,x⟫ := by
    rw [unitEdge,real_inner_smul_right,real_inner_smul_left,hl,real_inner_comm W x]
    ring
  have hr := Beyond.ratio_pos M
  have hu := abs_real_inner_le_norm A (unitEdge W)
  rw [ha,normal hw,mul_one,abs_mul,abs_of_pos hr] at hu
  have hv : |⟪unitEdge W,x⟫| ≤ ‖x‖/10 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hu,hk,mul_le_mul_of_nonneg_left hj hr.le]
  have he := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at he
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [moment_norm,normal hw]
  linarith only [he,sq_nonneg ‖x‖]

lemma momentum_floor {z : Bounds M} (H : MaximalFlight M Q V univ f)
    (h : z.Check (f S) (deriv f S)) :
    ∀ᶠ t in atTop, z.j ≤ ‖spin (f t) (deriv f t)‖ := by
  filter_upwards [eventually_ge_atTop S] with t ht
  have hm := h.extend H (mem_univ S) (mem_univ t) ht
  exact (le_add_of_nonneg_right (z.cost_nonneg z.torque_pos.le _)).trans hm.rotation

theorem inclination {z : Bounds M} (g : Comparison M f X Y W T)
    (h : Witness M r Q V f) (hr : 0 < r) (hz : z.Check (f S) (deriv f S))
    (hk : ‖initialSpin M Q V‖ ≤ ratio M*z.j/10) :
    99/100 * ‖moment (X 0) (Y 0)‖ ≤ ‖moment (unitEdge W) (moment (X 0) (Y 0))‖ := by
  have hc : ∀ᶠ t in atTop, Beyond.combined M f t = initialSpin M Q V :=
    (eventually_ge_atTop (0:ℝ)).mono fun _ ht =>
      Passage.conserved_from_launch h.maximal hr h.clearance ht
  have he := (Passage.periods g.law.duration).eventually (momentum_floor h.maximal hz)
  exact projected g.leaving (ge_of_tendsto (Passage.inner_limits g).2.norm he)
    (Passage.projection g hc) hk

end Tidal.Sight

end ThreeBody.Space
