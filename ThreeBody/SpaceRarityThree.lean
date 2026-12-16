module

public import ThreeBody.SpaceRarityPrice

/-! # Three exceptional masses at most -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning

/-- Exact sets, so that every listed exceptional ratio is realized. -/
structure ListAt (k : ℝ) (A B : Finset ℝ) : Prop where
  moving : A.card≤1
  still : B.card≤2
  disjoint : Disjoint A B
  left : ∀ q, q∈A ↔ costs k 19 q
  right : ∀ q, q∈B ↔ costs k 20 q

namespace ListAt
variable {A B : Finset ℝ} {k : ℝ}

theorem three (h : ListAt k A B) : (A∪B).card≤3 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add h.moving h.still)

theorem prices (h : ListAt k A B) {M : Masses} (hk : curvature (heaviest M)=k) :
    (price M 19 ↔ ratio (heaviest M)∈A) ∧
    (price M 20 ↔ ratio (heaviest M)∈B) ∧
    (price M 16 ∨ price M 18 ↔ ratio (heaviest M)∉A∪B) := by
  have hl := (h.left _).trans (member_iff hk 19)
  have hr := (h.right _).trans (member_iff hk 20)
  refine ⟨hl.symm,hr.symm,?_⟩
  rw [Finset.mem_union,hl,hr]
  constructor
  · rintro (u|u) (v|v) <;> have := unique_order u v <;> omega
  intro hu
  rcases mass_list M with j|j|j|j
  · exact .inl j
  · exact .inr j
  · exact (hu (.inl j)).elim
  exact (hu (.inr j)).elim

end ListAt

/-- For any shape of the lighter mass pair, there can be at most
one ratio needing order 19 and at most two ratios needing order 20.
The sets work simultaneously for all positive gravities. -/
theorem catalogue (k : ℝ) : ∃ A B : Finset ℝ, ListAt k A B := by
  obtain ⟨A,h₁,hA⟩ := precise (Arc.rising_count k)
  obtain ⟨B,h₂,hB⟩ := precise (Arc.still_count k Arc.positive)
  refine ⟨A,B,h₁,h₂,?_,hA,hB⟩
  rw [Finset.disjoint_left]
  intro q ha hb
  obtain ⟨M,hk,hr,h⟩ := (hA q).mp ha
  rw [←hr,hB,member_iff hk] at hb
  have := unique_order h hb
  omega

/-- Original mass units with the two lighter bodies held fixed, in
either order. -/
theorem at_most_three (b c : ℝ) :
    ∃ S : Finset ℝ, S.card≤3 ∧
      ∀ M : Masses, M.m₂=b → M.m₃=c → max b c≤M.m₁ →
        (M.m₁∉S ↔ price M 16 ∨ price M 18) := by
  obtain ⟨A,B,h⟩ := catalogue (1+b*c/(b-c)^2)
  refine ⟨(A∪B).image (fun q => q*(b+c)),Finset.card_image_le.trans h.three,?_⟩
  rintro M rfl rfl hm
  have hh : heaviest M=M := by rw [heaviest,ite_eq_left (max_le_iff.mp hm)]
  have hp := (h.prices (M:=M) (by rw [hh,split_eq])).2.2
  rw [hp,hh,Finset.mem_image]
  apply not_congr
  have he : ratio M*(M.m₂+M.m₃)=M.m₁ :=
    div_mul_cancel₀ _ (add_pos M.h₂ M.h₃).ne'
  constructor
  · rintro ⟨q,hq,h₀⟩
    rwa [←mul_right_cancel₀ (add_pos M.h₂ M.h₃).ne' (h₀.trans he.symm)]
  exact fun hq => ⟨_,hq,he⟩

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
