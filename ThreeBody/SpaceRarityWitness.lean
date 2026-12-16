module

public import ThreeBody.SpaceRarityIrrational

/-! # Both sharp orders occur at irrational mass ratios -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Program.ProofBox.Cluster

variable {M : Masses}

lemma short_impossible {n : ℕ} (hn : 18<n) (h : price M n)
    (hs : 59*M.m₂=41*M.m₃) (hm : max M.m₂ M.m₃≤M.m₁) :
    ∀ q : ℚ, ratio M≠q := by
  intro q hq
  apply hn.not_ge
  apply (h 18).mp
  rcases rational_third hs hm hq with p|p
  · exact (p 18).mpr (by decide)
  exact (p 18).mpr le_rfl

/-- Neither real interval example has any rational heaviest-to-pair ratio.
In particular this holds for every witness in either box. -/
lemma slope_irrational (h : Slope.Ratios M) (hc : price M 19) :
    ∀ q : ℚ, ratio M≠q := by
  apply short_impossible (by decide) hc h.share
  rw [max_le_iff]
  constructor <;> linarith only [h.band.1,M.h₂,M.h₃]

lemma still_irrational (h : Known.Ratios M) (hc : price M 20) :
    ∀ q : ℚ, ratio M≠q := by
  apply short_impossible (by decide) hc h.share
  rw [max_le_iff]
  constructor <;> linarith only [h.band.1,M.h₂,M.h₃]

theorem irrational_orders (G : ℝ) (hG : 0<G) :
    (∃ M : Masses, M.G=G ∧ Slope.Ratios M ∧ price M 19 ∧ ∀ q : ℚ, ratio M≠q) ∧
    (∃ N : Masses, N.G=G ∧ Known.Ratios N ∧ price N 20 ∧ ∀ q : ℚ, ratio N≠q) := by
  obtain ⟨M,hg,hr,hc⟩ := cutoff_nineteen G hG
  obtain ⟨N,hh,hs,_,hd⟩ := worst_masses G hG
  exact ⟨⟨M,hg,hr,hc,slope_irrational hr hc⟩,⟨N,hh,hs,hd,still_irrational hs hd⟩⟩

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
