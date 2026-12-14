module

public import ThreeBody.SpaceFlyoutOriginal
public import ThreeBody.SpatialBurrauTwoUnits

/-! # Combining both escape estimates with the two-unit ellipse windows -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

/-- The sharper binary separation bound and the sharper escape line
apply to the very same solution by uniqueness. -/
def Late (F : ℝ → Triple3) :=
  ∀ t : ℝ, 72 ≤ |t| → 1/648 < ‖pair (F t)‖ ∧ ‖pair (F t)‖ < 2 ∧
    32+7/4*(|t|-72) ≤ ‖away (F t)‖

lemma Permanent.late {ε : ℚ} (h : Permanent Q V f)
    (hr : ReachesBox ε) (hp : Nearby (ε:ℝ) Q V) : Late f := by
  obtain ⟨g,hg,_⟩ := Flyout.burrau_box hr hp
  have he : g = f := funext fun t =>
    h.unique isOpen_univ isPreconnected_univ (mem_univ _) hg.newton (mem_univ t)
  subst g
  intro t ht
  refine ⟨(h.distances t ht).1,(h.distances t ht).2.1,?_⟩
  rw [←Flyout.burrau_offset]
  exact (hg.distances t ht).2.2

theorem ReachesBox.both_estimates {ε : ℚ} (h : ReachesBox ε) (hp : Nearby (ε:ℝ) Q V) :
    ∃! f, Permanent Q V f ∧ Late f ∧ ∃ A B, Follows f 72 A B ∧
      ∀ s ≥ 72, ShortWindow f A B s (194400/(28+(s-72))^2) := by
  obtain ⟨f,⟨hf,hw⟩,hu⟩ := h.two_units hp
  exact ⟨f,⟨hf,hf.late h hp,hw⟩,fun g hg => hu g ⟨hg.1,hg.2.2⟩⟩

end Burrau

end ThreeBody.Space
