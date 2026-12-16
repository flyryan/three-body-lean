module

public import ThreeBody.SpaceRarityTwoSigns

/-! # Optimal number and degree of polynomial sign tests -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Polynomial
variable {d a b c : ℝ}

lemma signs_differ {p : ℚ[X]} {u v : ℝ}
    (hu : aeval u p≤0) (hv : 0<aeval v p) : signAt p u≠signAt p v := by
  unfold signAt tone
  rw [ite_eq_right hu.not_gt,ite_eq_left hv]
  split <;> decide

def guardPoly : ℚ[X] := Polynomial.X-C 11

theorem guard_degree : guardPoly.natDegree=1 := natDegree_X_sub_C _

theorem two_tests (h : Diagram d a b c) : Distinguishes d {guardPoly,thresholdPoly} := by
  intro u v _ hu hv
  have hu₁ : 11<(v:ℝ) := by linarith [h.order.1]
  by_cases hl : (u:ℝ)≤11
  · refine ⟨guardPoly,by simp,signs_differ ?_ ?_⟩
    · simpa only [guardPoly,map_sub,aeval_X,aeval_C,map_ofNat,sub_nonpos] using hl
    simpa only [guardPoly,map_sub,aeval_X,aeval_C,map_ofNat,sub_pos] using hu₁
  refine ⟨thresholdPoly,by simp,signs_differ ?_ ((above h hu₁).mpr hv)⟩
  exact le_of_not_gt (mt (above h (not_le.mp hl)).mp hu.not_gt)

/-- No single polynomial of any degree suffices on the whole rational ray.
No finite family of lower-degree tests suffices either. A linear test and
a degree 29 test attain both bounds simultaneously. -/
theorem budget (h : Diagram d a b c) (count degree : ℕ) :
    (∃ s : Finset ℚ[X], Distinguishes d s ∧ s.card≤count ∧
      ∀ p∈s, p.natDegree≤degree) ↔ 2≤count ∧ 29≤degree := by
  constructor
  · rintro ⟨s,hs,hc,hd⟩
    obtain ⟨p,hp,h₁⟩ := needs_degree h hs
    exact ⟨(needs_two h hs).trans hc,h₁.trans (hd p hp)⟩
  rintro ⟨hc,hd⟩
  refine ⟨{guardPoly,thresholdPoly},two_tests h,Finset.card_le_two.trans hc,?_⟩
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl
  · rw [guard_degree]; omega
  rwa [threshold_degree]

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
