module

public import ThreeBody.SpaceRarityOptBoundary

/-! # Sharp uniform mass cutoff, unique worst split, and certified decimal brackets -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning

/-- Intrinsic characterization in terms of the two ordinary mass ratios.
The universal cutoff has one exceptional split at equality, which continues
to require exactly order 18 for every higher ratio. -/
structure Optimal (q x : ℝ) : Prop where
  cutoff : universal q
  boundary : ∀ M : Masses, ratio (heaviest M)=q →
    (price M 16 ↔ fractionOf M≠x) ∧ (price M 18 ↔ fractionOf M=x)
  higher : ∀ M : Masses, q≤ratio (heaviest M) → fractionOf M=x → price M 18
  witness : ∀ r G : ℝ, q≤r → 0<G → ∃ M : Masses, M.G=G ∧
    ratio (heaviest M)=r ∧ fractionOf M=x ∧ price M 18

theorem Arc.Best.optimal {k : ℝ} (h : Arc.Best k) : Optimal (onset k) (Arc.toShare k) := by
  refine ⟨h.uniform,h.boundary,fun _ hq hf => h.there hf hq,?_⟩
  obtain ⟨b,c,hb,hc,hs,hw⟩ := h.witness
  have hn : b≠c := by
    intro he
    have hk := h.curve
    rw [he] at hs
    simp [parameter] at hs
    linarith only [hk,hs]
  intro r G hr hg
  obtain ⟨M,hG,_,h₂,h₃,hh,hq,hm⟩ := hw r G hr hg
  refine ⟨M,hG,hq,?_,hm⟩
  rw [fractionOf,hh,h₂,h₃,Arc.share_formula hb hc hn,hs]

theorem optimum : ∃ q x, Optimal q x := by
  obtain ⟨_,h⟩ := Arc.best
  exact ⟨_,_,h.optimal⟩

theorem Optimal.unique {q x r y : ℝ} (h : Optimal q x) (g : Optimal r y) :
    q=r ∧ x=y := by
  obtain ⟨k,hk⟩ := Arc.best
  have e := ((universal_iff hk).mp h.cutoff).trans ((universal_iff hk).mp g.cutoff).symm
  subst r
  obtain ⟨M,_,hM,he,hp⟩ := h.witness q 1 le_rfl zero_lt_one
  exact ⟨rfl,he.symm.trans ((g.boundary M hM).2.mp hp)⟩

theorem Optimal.bounds {q x : ℝ} (h : Optimal q x) :
    Opt.digits 120 Opt.ratioDigits q ∧ Opt.digits 60 Opt.fractionDigits x := by
  obtain ⟨_,b⟩ := Arc.best
  obtain ⟨rfl,rfl⟩ := h.unique b.optimal
  exact ⟨Opt.ratio_bound b,Opt.fraction_bound b⟩

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
