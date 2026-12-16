module

public import ThreeBody.SpaceRarityOnset

/-! # All four exact orders for arbitrary real masses -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning
variable {M : Masses} {k q b c G : ℝ} {A B : Finset ℝ}

lemma ListAt.above (h : ListAt k A B) (hk : 1<k) (hq : q∈A∪B) : onset k≤q := by
  obtain ⟨M,hm,hr⟩ := Arc.provide hk (le_trans (by norm_num) (h.large hq).le)
  by_contra! hp
  have h₁ := (short_exact hm hk).mpr (hr.trans_lt hp)
  exact (h.prices hm).2.2.mp (.inl h₁) (hr.symm ▸ hq)

/-- Index 16 suffices strictly below the threshold. At or above it,
the lists for indices 19 and 20 take precedence over index 18. -/
theorem ListAt.diagram (h : ListAt k A B) (hm : curvature (heaviest M)=k) (hk : 1<k) :
    (price M 16 ↔ ratio (heaviest M)<onset k) ∧
    (price M 18 ↔ onset k≤ratio (heaviest M) ∧ ratio (heaviest M)∉A∪B) ∧
    (price M 19 ↔ ratio (heaviest M)∈A) ∧
    (price M 20 ↔ ratio (heaviest M)∈B) := by
  obtain ⟨ha,hb,hc⟩ := h.prices hm
  have hj := short_exact hm hk
  refine ⟨hj,?_,ha,hb⟩
  rw [←not_lt,←hj]
  constructor
  · intro hu
    refine ⟨fun hv => ?_,hc.mp (.inr hu)⟩
    have := unique_order hu hv
    omega
  exact fun hx => (hc.mpr hx.2).resolve_left hx.1

theorem ListAt.physical (h : ListAt (parameter b c) A B)
    (hb : M.m₂=b) (hc : M.m₃=c) (hl : max b c≤M.m₁) (hne : b≠c) :
    (price M 16 ↔ ratio M<onset (parameter b c)) ∧
    (price M 18 ↔ onset (parameter b c)≤ratio M ∧ ratio M∉A∪B) ∧
    (price M 19 ↔ ratio M∈A) ∧
    (price M 20 ↔ ratio M∈B) := by
  subst b c
  have hh : heaviest M=M := by rw [heaviest,ite_eq_left (max_le_iff.mp hl)]
  simpa only [hh] using h.diagram (M:=M) (by rw [hh,split_eq]; rfl)
    (Arc.unequal M.h₂ M.h₃ hne)

theorem full_diagram {x y : ℝ} (h : Splits x y) (hb : 0<b) (hc : 0<c) (hne : b≠c) :
    ∃ A B : Finset ℝ, ListAt (parameter b c) A B ∧
      (A∪B).card=countAt x y (lighter b c) ∧
      11<onset (parameter b c) ∧ (∀ q∈A∪B, onset (parameter b c)≤q) ∧
      ∀ M : Masses, M.m₂=b → M.m₃=c → max b c≤M.m₁ →
        (price M 16 ↔ ratio M<onset (parameter b c)) ∧
        (price M 18 ↔ onset (parameter b c)≤ratio M ∧ ratio M∉A∪B) ∧
        (price M 19 ↔ ratio M∈A) ∧ (price M 20 ↔ ratio M∈B) := by
  obtain ⟨A,B,j⟩ := catalogue (parameter b c)
  have hk := Arc.unequal hb hc hne
  exact ⟨A,B,j,h.count hb hc j,onset_bound hk,fun _ => j.above hk,
    fun _ h₁ h₂ h₃ => j.physical h₁ h₂ h₃ hne⟩

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
