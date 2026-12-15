module

public import ThreeBody.SpatialAverageSquare

/-! # The exact time average for a radial limiting pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

def oscillation (a n θ t : ℝ) := (a^2/n)*primitive centered (n*t+θ)

lemma bounded_oscillation (a n θ t : ℝ) : |oscillation a n θ t| ≤ |a^2/n| * 4 := by
  rw [oscillation,abs_mul]
  exact mul_le_mul_of_nonneg_left (square_bound _) (abs_nonneg _)

lemma oscillation_rate (a θ t : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (oscillation a n θ)
      ((a * profile (n*t+θ))^2 - 5/2*a^2) t := by
  have he := ((slope centered_cont (n*t+θ)).comp t
    (((hasDerivAt_id' t).const_mul n).add_const θ)).const_mul (a^2/n)
  convert! he using 1
  rw [centered]
  field_simp

lemma correction (A : E) (a θ : ℝ) {n : ℝ} (hn : 0 < n) :
    ∃ P : ℝ → E, (∃ K, ∀ t, ‖P t‖ ≤ K) ∧ ∀ t, HasDerivAt P
      ((a*profile (n*t+θ))^2 • A - (5/2*a^2) • A) t := by
  refine ⟨fun t => oscillation a n θ t • A,⟨|a^2/n| * 4*‖A‖,?_⟩,?_⟩
  · intro t
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (bounded_oscillation _ _ _ _) (norm_nonneg _)
  intro t
  rw [← sub_smul]
  exact (oscillation_rate a θ t hn).smul_const A

lemma radial_mean (M : Masses) (W d : E) (θ : ℝ) (hl : 0 < l) :
    ∃ P : ℝ → E, (∃ K, ∀ t, ‖P t‖ ≤ K) ∧ ∀ t, HasDerivAt P
      (leading M W (RadialPhase.radial (gm M) l θ t • d) -
        (5/2*(gm M/l^2)^2) • leading M W d) t := by
  simp only [quadratic,RadialPhase.radial]
  exact correction _ _ _ (div_pos (pow_pos hl _) (gm_pos M))

end Tidal.Average

end ThreeBody.Space
