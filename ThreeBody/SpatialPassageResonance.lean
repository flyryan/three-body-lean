module

public import ThreeBody.SpatialPassageHodograph
public import ThreeBody.SpatialPassageProjection

/-! # Excluding a constant relative speed from bounded orbital data -/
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
open Beyond (ratio)
open Flyout (outerMass innerMass)

def energy (M : Masses) (x y : E) := ‖y‖^2/2 - gm M/‖x‖

lemma area_cost {X Y : ℝ → E} (g : Comparison M f X Y W T) (hk : k ≠ 0)
    (h : fixedNorm Y W k) (t : ℝ) :
    k^2 * ((gm M)^2 + 2*energy M (X t) (Y t)*‖moment (X t) (Y t)‖^2) ≤
    ‖W‖^2 * ‖moment (X t) (Y t)‖^2 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (moment_le W (moment (X t) (Y t))) 2
  rw [hodograph g hk h t,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    RadialPhase.vector_norm (gm_pos M) (g.law.clear t),mul_pow,mul_pow] at he
  refine le_trans (le_of_eq ?_) he
  have hp := gm_pos M
  have ht := g.law.clear t
  unfold energy
  field_simp

lemma reduced (M : Masses) : outerMass M * ratio M = innerMass M := by
  have ha := M.h₁
  have hb := add_pos M.h₂ M.h₃
  have ht := M.total_pos
  unfold outerMass innerMass ratio left right
  field_simp

/-- Sufficient strict test for a single relative speed to oscillate,
in terms of upper bounds for the binary spin and minus its energy. -/
def Reject (M : Masses) (k a b : ℝ) :=
  2*(ratio M+k^2)*a*b^2 < k^2*(gm M)^2

lemma cost_bound (hh : -a ≤ energy M x y) (hj : ‖moment x y‖ ≤ b)
    (ha : 0 ≤ a) (he : ratio M * energy M x y + ‖W‖^2/2 ≤ 0)
    (hk : k^2 * ((gm M)^2 + 2*energy M x y*‖moment x y‖^2) ≤
      ‖W‖^2 * ‖moment x y‖^2) : ¬ Reject M k a b := by
  have hr := Beyond.ratio_pos M
  have hv : ‖W‖^2 - 2*k^2*energy M x y ≤ 2*(ratio M+k^2)*a := by
    linarith only [he,mul_le_mul_of_nonneg_left hh
      (show 0 ≤ ratio M+k^2 by positivity)]
  have hu := mul_le_mul hv (pow_le_pow_left₀ (norm_nonneg _) hj 2) (sq_nonneg _)
    (by positivity)
  unfold Reject
  linarith only [hu,hk]

end Tidal.Passage

end ThreeBody.Space
