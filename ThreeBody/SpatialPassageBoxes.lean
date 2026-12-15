module

public import ThreeBody.SpatialPassageAccuracy

/-! # Explicit upper bounds on spin in both terminal enclosures -/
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
open Search (realize)
open Newton.Burrau (terminal)
open Newton.Pythagoras (finalBox)

lemma first_center :
    ‖pair (realize terminal.q)‖ ≤ 14 ∧ ‖pair (realize terminal.v)‖ ≤ 3 ∧
    ‖spin (realize terminal.q) (realize terminal.v)‖ ≤ 335/1000 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm3]
    norm_num [spin,moment,pair,realize,Search.point,terminal]

lemma second_center :
    ‖pair (realize finalBox.q)‖ ≤ 14 ∧ ‖pair (realize finalBox.v)‖ ≤ 3 ∧
    ‖spin (realize finalBox.q) (realize finalBox.v)‖ ≤ 199/100 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm3]
    norm_num [spin,moment,pair,realize,Search.point,finalBox]

lemma burrau_spin (hq : ‖P-realize terminal.q‖ ≤ (1/10000:ℚ))
    (hv : ‖Z-realize terminal.v‖ ≤ (1/10000:ℚ)) : ‖spin P Z‖ ≤ 34/100 := by
  obtain ⟨hx,hy,hj⟩ := first_center
  exact (spin_error hq hv hx hy).trans (by linarith only [hj])

lemma right_spin (hq : ‖P-realize finalBox.q‖ ≤ (1/10000:ℚ))
    (hv : ‖Z-realize finalBox.v‖ ≤ (1/10000:ℚ)) : ‖spin P Z‖ ≤ 2 := by
  obtain ⟨hx,hy,hj⟩ := second_center
  exact (spin_error hq hv hx hy).trans (by linarith only [hj])

end Tidal.Passage

end ThreeBody.Space
