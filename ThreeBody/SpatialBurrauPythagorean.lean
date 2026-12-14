module

public import ThreeBody.SpatialBurrauJoin

/-! # The escape question for Burrau’s exact Pythagorean orbit -/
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

variable {gs : List Newton.Panel}

theorem two_tails (H : MaximalFlight masses Q 0 D f) (hq : Sundman.ordinary Q)
    (h : Ejection D f) : D = univ ∧ (∀ t, Newton.Apart (f t) (1/2500)) ∧
    ∀ t : ℝ, 72 ≤ |t| → ‖pair (f t)‖ < 2 ∧ 32+3/2*(|t|-72) ≤ ‖away (f t)‖ := by
  refine ⟨eq_univ_of_forall fun t => (h.both H hq t).1,
    fun t => (h.both H hq t).2.1,fun t ht => ?_⟩
  rw [(h.both H hq t).2.2]
  exact ⟨h.tailBound.binary _ ht,h.tailBound.distance _ ht⟩

lemma bounded (H : MaximalFlight masses Q 0 D f) (hq : Sundman.ordinary Q)
    (h : Ejection D f) : ∃ K : ℝ, ∀ t : ℝ, ‖pair (f t)‖ ≤ K := by
  obtain ⟨hd,_,ht⟩ := two_tails H hq h
  have hc : ContinuousOn (fun t => pair (f t)) (Icc (-72:ℝ) 72) :=
    fun t _ => (pair_cont.continuousAt.comp
      (H.flight.laws _ (show t ∈ D by rw [hd]; trivial)).cont).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max B 2,fun t => ?_⟩
  rcases le_total |t| 72 with hl|hl
  · exact (hB t (abs_le.mp hl)).trans (le_max_left _ _)
  exact (ht t hl).1.le.trans (le_max_right _ _)

/-- All conclusions on the original Pythagorean data, including existence,
without assuming any prior solution or any noncollision hypothesis. -/
theorem pythagorean (ha : Newton.Burrau.test gs = true) :
    ∃! F : ℝ → Triple3,
      MaximalFlight Seven.masses Seven.initial 0 univ F ∧
      (∀ t : ℝ, 1/2500 ≤ ‖(F t).2.1-(F t).1‖ ∧ 1/2500 ≤ ‖(F t).2.2-(F t).2.1‖ ∧
        1/2500 ≤ ‖(F t).2.2-(F t).1‖) ∧
      Tendsto (fun t => ‖(F t).1-(1/9:ℝ) • ((4:ℝ) • (F t).2.1+(5:ℝ) • (F t).2.2)‖)
        atTop atTop ∧
      (∃ K : ℝ, ∀ t : ℝ, ‖(F t).2.2-(F t).2.1‖ ≤ K) ∧
      ∀ t : ℝ, 72 ≤ |t| → ‖(F t).2.2-(F t).2.1‖ < 2 ∧
        32 + 3/2*(|t|-72) ≤ ‖(F t).1-(1/9:ℝ) • ((4:ℝ) • (F t).2.1+(5:ℝ) • (F t).2.2)‖ := by
  obtain ⟨D,F,H⟩ := spatial masses initial 0 Horizon.ordinary_seven
  have h := from_rest H ha
  obtain ⟨rfl,hc,ht⟩ := two_tails H Horizon.ordinary_seven h
  refine ⟨F,⟨H,hc,h.tailBound.limit,bounded H Horizon.ordinary_seven h,ht⟩,?_⟩
  intro G hG
  exact funext fun t => (hG.1.unique H).2 (mem_univ t)

end Burrau

end ThreeBody.Space
