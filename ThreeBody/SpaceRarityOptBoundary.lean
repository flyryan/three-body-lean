module

public import ThreeBody.SpaceRarityOptDigits

/-! # The one physical lighter split where index 16 fails at the universal boundary -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning

/-- The lighter body's share of the sum of the two smaller masses. -/
def fractionOf (M : Masses) := lighter (heaviest M).m₂ (heaviest M).m₃

namespace Arc

variable {k j : ℝ} {M : Masses}

lemma Best.strict (b : Best k) (hj : 1<j) (hne : j≠k) : onset k<onset j := by
  have hs := (b.maximal j hj).lt_of_ne (fun h =>
    hne (Best.unique ⟨hj,fun i hi => (b.maximal i hi).trans h.ge⟩ b))
  rw [onset,onset,div_lt_div_iff₀ (summit_pos b.curve) (summit_pos hj)]
  linarith only [hs]

lemma Best.same (b : Best k) (hf : fractionOf M=toShare k) :
    (heaviest M).m₂≠(heaviest M).m₃ ∧
      parameter (heaviest M).m₂ (heaviest M).m₃=k := by
  unfold fractionOf at hf
  have h₁ := (heaviest M).h₂
  have h₂ := (heaviest M).h₃
  have hn : (heaviest M).m₂≠(heaviest M).m₃ := by
    intro he
    rw [he,equal_share h₂] at hf
    exact (share_half b.curve).ne hf.symm
  exact ⟨hn,(split_cmp h₁ h₂ hn b.curve).2.1.mp hf⟩

lemma Best.other (b : Best k) (hf : fractionOf M≠toShare k)
    (hq : ratio (heaviest M)≤onset k) : price M 16 := by
  rw [order_sixteen]
  by_cases he : (heaviest M).m₂=(heaviest M).m₃
  · exact .inl he
  have h₁ := (heaviest M).h₂
  have h₂ := (heaviest M).h₃
  exact .inr (hq.trans_lt (b.strict (unequal h₁ h₂ he)
    fun e => hf ((split_cmp h₁ h₂ he b.curve).2.1.mpr e)))

lemma Best.there (b : Best k) (hf : fractionOf M=toShare k)
    (hq : onset k≤ratio (heaviest M)) : price M 18 := by
  have he : curvature (heaviest M)=k := by rw [split_eq]; exact (b.same hf).2
  exact (b.no_exceptions.diagram he b.curve).2.1.mpr ⟨hq,by simp⟩

theorem Best.boundary (b : Best k) (M : Masses)
    (hq : ratio (heaviest M)=onset k) :
    (price M 16 ↔ fractionOf M≠toShare k) ∧
    (price M 18 ↔ fractionOf M=toShare k) := by
  refine ⟨⟨?_,fun h => b.other h hq.le⟩,⟨?_,fun h => b.there h hq.ge⟩⟩
  · intro h he
    have := unique_order h (b.there he hq.ge)
    omega
  intro h
  by_contra hn
  have := unique_order h (b.other hn hq.le)
  omega

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
