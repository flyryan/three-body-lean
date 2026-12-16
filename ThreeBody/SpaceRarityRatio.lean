module

public import ThreeBody.SpaceRarityCosts

/-! # Only finitely many exceptional ratios in every split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning

/-- As the largest mass varies with the other masses in a fixed ratio,
at most 110 ratios of the largest mass to their sum need order above 18.
The split may be irrational. The sets work for all gravity constants
and either order of the two lighter bodies. -/
theorem exceptional (k : ℝ) :
    ∃ A B : Finset ℝ, A.card≤44 ∧ B.card≤66 ∧ (A∪B).card≤110 ∧
      ∀ M : Masses, curvature (heaviest M)=k →
        (price M 19 → ratio (heaviest M)∈A) ∧
        (price M 20 → ratio (heaviest M)∈B) ∧
        (ratio (heaviest M)∉A∪B → price M 16 ∨ price M 18) := by
  obtain ⟨A,ha,hu⟩ := nineteen k
  obtain ⟨B,hb,hv⟩ := twenty k
  refine ⟨A,B,ha,hb,(Finset.card_union_le _ _).trans (Nat.add_le_add ha hb),?_⟩
  intro M h
  have h₁ := fun j : price M 19 => hu _ ⟨M,h,rfl,j⟩
  have h₂ := fun j : price M 20 => hv _ ⟨M,h,rfl,j⟩
  refine ⟨h₁,h₂,?_⟩
  intro h₀
  rcases mass_list M with j|j|j|j
  · exact .inl j
  · exact .inr j
  · exact (h₀ (Finset.mem_union_left _ (h₁ j))).elim
  exact (h₀ (Finset.mem_union_right _ (h₂ j))).elim

lemma split_eq (M : Masses) :
    curvature M = 1+M.m₂*M.m₃/(M.m₂-M.m₃)^2 := by
  unfold curvature contrast Flyout.left Flyout.right
  have hh := (add_pos M.h₂ M.h₃).ne'
  rw [←sub_div,div_pow,div_mul_div_comm,←sq,div_div_div_cancel_right₀ (pow_ne_zero 2 hh)]

/-- Equivalent bound in the original mass coordinate with two inputs fixed. -/
theorem fixed (b c : ℝ) :
    ∃ S : Finset ℝ, S.card≤110 ∧
      ∀ M : Masses, M.m₂=b → M.m₃=c → max b c≤M.m₁ →
        M.m₁∉S → price M 16 ∨ price M 18 := by
  obtain ⟨A,B,_,_,h,hc⟩ := exceptional (1+b*c/(b-c)^2)
  refine ⟨(A∪B).image (fun q => q*(b+c)),Finset.card_image_le.trans h,?_⟩
  rintro M rfl rfl hm he
  have hh : heaviest M=M := by rw [heaviest,ite_eq_left (max_le_iff.mp hm)]
  apply (hc M (by rw [hh,split_eq])).2.2
  rw [hh]
  intro h₀
  exact he (Finset.mem_image.mpr ⟨ratio M,h₀,div_mul_cancel₀ _ (add_pos M.h₂ M.h₃).ne'⟩)

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
