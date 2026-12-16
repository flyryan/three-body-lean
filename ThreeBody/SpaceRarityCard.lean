module

public import ThreeBody.SpaceRarityTurns

/-! # Counting the admissible roots before recovering masses -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

open Turning
variable {P : ℝ → Prop} {k : ℝ}

lemma one (h : ∀ a b, P a → P b → a<b → False) : Limits P 1 := by
  by_cases he : ∃ x, P x
  · obtain ⟨a,ha⟩ := he
    refine ⟨{a},by simp,?_⟩
    intro x hx
    exact Finset.mem_singleton.mpr (le_antisymm (not_lt.mp (h a x ha hx))
      (not_lt.mp (h x a hx ha)))
  exact ⟨∅,by simp,fun x hx => (he ⟨x,hx⟩).elim⟩

lemma two (h : ∀ a b c, P a → P b → P c → a<b → b<c → False) :
    Limits P 2 := by
  by_cases he : ∃ a b, P a ∧ P b ∧ a<b
  · obtain ⟨a,b,ha,hb,hab⟩ := he
    refine ⟨{a,b},?_,?_⟩
    · simp [hab.ne]
    intro x hx
    rw [Finset.mem_insert,Finset.mem_singleton]
    rcases lt_trichotomy x a with l|l|l
    · exact (h x a b hx ha hb l hab).elim
    · exact .inl l
    rcases lt_trichotomy x b with r|r|r
    · exact (h a x b ha hx hb l r).elim
    · exact .inr r
    exact (h a b x ha hb hx hab r).elim
  exact (one (P:=P) (fun a b ha hb hab => he ⟨a,b,ha,hb,hab⟩)).weaken
    (by decide) (fun _ hx => hx)

/-- Only zeros in the interior are needed, by the strict interval cover. -/
def zero (k : ℝ) (e : Expr) (t : ℝ) : Prop :=
  Interior k t ∧ (moving k t e).val=0

lemma slide_count (cert : Band.Clear declines broad middle bearing) :
    Limits (zero k slide) 1 :=
  one fun _ _ ha hb hab => no_second cert ha.1 hb.1 hab ha.2 hb.2

lemma rock_count (cert : Band.Clear recovers broad middle bearing) :
    Limits (zero k rock) 2 :=
  two fun _ _ _ ha hb hc hab hbc => no_third cert ha.1 hb.1 hc.1 hab hbc ha.2 hb.2 hc.2

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
