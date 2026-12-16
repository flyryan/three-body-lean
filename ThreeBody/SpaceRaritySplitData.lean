module

public import ThreeBody.SpaceRaritySplits

/-! # Every listed exceptional mass at every gravity -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace ListAt
open Turning
variable {A B : Finset ℝ} {b c G q : ℝ}

lemma large {k : ℝ} (h : ListAt k A B) (hq : q∈A∪B) : 11<q := by
  rcases Finset.mem_union.mp hq with hl|hr
  · obtain ⟨t,ht,rfl⟩ := Arc.moving_ratio ((h.left q).mp hl)
    exact ht.1.heavy
  obtain ⟨t,ht,rfl⟩ := Arc.still_ratio ((h.right q).mp hr)
  exact ht.1.heavy

theorem read (h : ListAt (parameter b c) A B) {M : Masses}
    (hb : M.m₂=b) (hc : M.m₃=c) (hl : max b c≤M.m₁) :
    (price M 19 ↔ ratio M∈A) ∧
    (price M 20 ↔ ratio M∈B) ∧
    (price M 16 ∨ price M 18 ↔ ratio M∉A∪B) := by
  subst b c
  have hh : heaviest M=M := by rw [heaviest,ite_eq_left (max_le_iff.mp hl)]
  simpa only [hh] using h.prices (M:=M) (by rw [hh,split_eq]; rfl)

/-- Every listed ratio occurs at these very masses and any prescribed
gravity. The exceptional heaviest masses are q times the sum of the other two. -/
theorem realize (h : ListAt (parameter b c) A B) (hb : 0<b) (hc : 0<c) (hg : 0<G)
    (hq : q∈A∪B) : ∃ M : Masses,
    M.G=G ∧ M.m₁=q*(b+c) ∧ M.m₂=b ∧ M.m₃=c ∧ max b c<M.m₁ ∧
      (price M 19 ↔ q∈A) ∧ (price M 20 ↔ q∈B) := by
  have hp := h.large hq
  obtain ⟨M,hm,hb',hc',hg',hh,hk,hr⟩ :=
    Arc.set_ratio hb hc hg (show 1≤q by linarith only [hp]) (rfl : _=parameter b c)
  obtain ⟨hu,hv,_⟩ := h.prices (M:=M) (by rwa [hh])
  rw [hh,hr] at hu hv
  refine ⟨M,hg',hm,hb',hc',?_,hu,hv⟩
  rw [hm,max_lt_iff]
  have he := lt_mul_of_one_lt_left (add_pos hb hc) (show 1<q by linarith only [hp])
  exact ⟨(lt_add_of_pos_right _ hc).trans he,(lt_add_of_pos_left _ hb).trans he⟩

lemma unique {k : ℝ} {L R : Finset ℝ} (h : ListAt k A B) (g : ListAt k L R) :
    A=L ∧ B=R :=
  ⟨Finset.ext fun q => (h.left q).trans (g.left q).symm,
   Finset.ext fun q => (h.right q).trans (g.right q).symm⟩

end ListAt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
