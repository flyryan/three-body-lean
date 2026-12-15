module

public import ThreeBody.SpatialPassageMeasured

/-! # Controlling both terminal boxes in three dimensions -/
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
lemma perturbation (x y w d : E) :
    moment x y - moment w d = moment (x-w) y + moment w (y-d) := by
  ext i
  fin_cases i <;> simp [moment] <;> ring

/-- A common error estimate in the two terminal boxes. -/
lemma spin_error (hq : ‖Q-P‖ ≤ (1/10000:ℚ)) (hv : ‖V-Z‖ ≤ (1/10000:ℚ))
    (hx : ‖pair P‖ ≤ 14) (hy : ‖pair Z‖ ≤ 3) :
    ‖spin Q V‖ ≤ ‖spin P Z‖ + 1/200 := by
  have h₁ : ‖pair Q - pair P‖ ≤ 1/5000 := by
    rw [show pair Q - pair P = pair (Q-P) by simp only [pair,Prod.snd_sub,Prod.fst_sub]; abel]
    exact (relative_norm Seven.masses hq).2.trans (by norm_num)
  have h₂ : ‖pair V - pair Z‖ ≤ 1/5000 := by
    rw [show pair V - pair Z = pair (V-Z) by simp only [pair,Prod.snd_sub,Prod.fst_sub]; abel]
    exact (relative_norm Seven.masses hv).2.trans (by norm_num)
  have hu : ‖pair V‖ ≤ 4 := by
    linarith only [h₂,hy,norm_le_norm_sub_add (pair V) (pair Z)]
  have ha := (moment_le _ _).trans (mul_le_mul h₁ hu (norm_nonneg _) (by norm_num))
  have hb := (moment_le _ _).trans (mul_le_mul hx h₂ (norm_nonneg _) (by norm_num))
  have hh := norm_sub_norm_le (spin Q V) (spin P Z)
  unfold spin at hh ⊢
  rw [perturbation] at hh
  have he := hh.trans ((norm_add_le _ _).trans (add_le_add ha hb))
  linarith only [he]

lemma binary_floor (hv : 0 < b) (h : b ≤ ‖pair P‖) (M : Masses) (V : Triple3) :
    ‖pair V‖^2/2 - gm M/b ≤ specific M P V :=
  sub_le_sub_left (div_le_div_of_nonneg_left (gm_pos M).le hv h) _

end Tidal.Passage

end ThreeBody.Space
