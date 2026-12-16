module

public import ThreeBody.SpaceRarityLocation
public import ThreeBody.SpaceRarityUp7

/-! # Dependence of the precise order on the two mass ratios -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning Locator

lemma Offset.same {M N : Masses} (h : ratio M=ratio N) : offset M=offset N := by
  rw [ratio_eq,ratio_eq,(div_eq_div_iff (offset_pos M).ne' (offset_pos N).ne')] at h
  linarith only [h]

lemma agree {M N : Masses} (hk : curvature (heaviest M)=curvature (heaviest N))
    (hr : ratio (heaviest M)=ratio (heaviest N)) (n : ℕ) :
    Suffices M n ↔ Suffices N n := by
  by_cases hl : 16≤n
  · by_cases hu : n≤19
    · obtain ⟨h₁,h₂⟩ := heaviest_first M
      obtain ⟨h₃,h₄⟩ := heaviest_first N
      rw [←reorder M n,←reorder N n,first_mass h₁ h₂ hl hu,first_mass h₃ h₄ hl hu,
        barrier_iff _ hl hu,barrier_iff _ hl hu,hk,Offset.same hr]
    have hb : 20≤n := by omega
    exact iff_of_true (suffices_of_twenty M hb) (suffices_of_twenty N hb)
  exact iff_of_false (fun h => hl (necessary h)) (fun h => hl (necessary h))

lemma member_iff {k : ℝ} {M : Masses} (hk : curvature (heaviest M)=k) (n : ℕ) :
    costs k n (ratio (heaviest M)) ↔ price M n := by
  constructor
  · rintro ⟨N,he,hr,h⟩ m
    exact (agree (hk.trans he.symm) hr.symm m).trans (h m)
  exact fun h => ⟨M,hk,rfl,h⟩

lemma unique_order {M : Masses} {i j : ℕ} (h : price M i) (g : price M j) : i=j :=
  le_antisymm ((h _).mp ((g _).mpr le_rfl)) ((g _).mp ((h _).mpr le_rfl))

lemma precise {k : ℝ} {n m : ℕ} (h : Limits (costs k n) m) :
    ∃ s : Finset ℝ, s.card≤m ∧ ∀ q, q∈s ↔ costs k n q := by
  classical
  obtain ⟨s,hs,ht⟩ := h
  refine ⟨s.filter (costs k n),(Finset.card_filter_le _ _).trans hs,fun q => ?_⟩
  rw [Finset.mem_filter]
  exact ⟨And.right,fun hx => ⟨ht q hx,hx⟩⟩

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
