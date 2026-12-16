module

public import ThreeBody.SpaceRaritySharp

/-! # Complete physical price lists at the sharp split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Example

variable {a b c : ℝ}

theorem sorted (h : Example a b c) : 57<a ∧ a<b ∧ b<c := by
  have hu := h.low
  have hv := h.mid
  have hw := h.high
  constructor
  · linarith only [hu]
  constructor <;> linarith only [hu,hv,hw]

theorem read {M : Masses} (h : Example a b c) (hs : 59*M.m₂=41*M.m₃)
    (hm : M.m₃≤M.m₁) :
    (price M 19 ↔ ratio M=b) ∧
    (price M 20 ↔ ratio M=a ∨ ratio M=c) ∧
    (price M 16 ∨ price M 18 ↔ ratio M≠a ∧ ratio M≠b ∧ ratio M≠c) := by
  have hh : heaviest M=M := by
    rw [heaviest,ite_eq_left ⟨by linarith only [hs,hm,M.h₃],hm⟩]
  obtain ⟨hb,ha,hr⟩ := h.all.prices (M:=M) (by rw [hh]; exact shares hs)
  simp only [hh,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hb ha hr
  exact ⟨hb,ha,hr.trans (by tauto)⟩

theorem exact_masses (h : Example a b c) (G : ℝ) (hg : 0<G) :
    ∃ M N P : Masses,
      (M.G=G ∧ M.m₁=100*a ∧ M.m₂=41 ∧ M.m₃=59 ∧ price M 20) ∧
      (N.G=G ∧ N.m₁=100*b ∧ N.m₂=41 ∧ N.m₃=59 ∧ price N 19) ∧
      (P.G=G ∧ P.m₁=100*c ∧ P.m₂=41 ∧ P.m₃=59 ∧ price P 20) := by
  have f := fun q (hq : 57<q) => Arc.set_ratio
    (show (0:ℝ)<41 by norm_num) (show (0:ℝ)<59 by norm_num) hg
    (show 1≤q by linarith) (show (1:ℝ)+41*59/(41-59)^2=2743/324 by norm_num)
  obtain ⟨hl,hm,hu⟩ := h.sorted
  obtain ⟨M,h₁,h₂,h₃,hg₁,hh₁,hk₁,hr₁⟩ := f a hl
  obtain ⟨N,i₁,i₂,i₃,hg₂,hh₂,hk₂,hr₂⟩ := f b (hl.trans hm)
  obtain ⟨P,j₁,j₂,j₃,hg₃,hh₃,hk₃,hr₃⟩ := f c ((hl.trans hm).trans hu)
  refine ⟨M,N,P,⟨hg₁,by rw [h₁]; ring,h₂,h₃,?_⟩,⟨hg₂,by rw [i₁]; ring,i₂,i₃,?_⟩,
    ⟨hg₃,by rw [j₁]; ring,j₂,j₃,?_⟩⟩
  · apply (h.all.prices (M:=M) (by rwa [hh₁])).2.1.mpr
    simp [hh₁,hr₁]
  · apply (h.all.prices (M:=N) (by rwa [hh₂])).1.mpr
    simp [hh₂,hr₂]
  apply (h.all.prices (M:=P) (by rwa [hh₃])).2.1.mpr
  simp [hh₃,hr₃]

end Example

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
