module

public import LineGuard.Special
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

/-! An independence test by rational recovery in the opposite direction. -/

open Cardinal Set AlgebraicIndependent

theorem parameters {ι : Type} [Finite ι] {x y : ι → ℝ}
    (hy : AlgebraicIndependent ℚ y) (h : ∀ i, y i ∈ IntermediateField.adjoin ℚ (range x)) :
    AlgebraicIndependent ℚ x := by
  classical
  let M := matroid ℚ ℝ
  have h₁ : M.Indep (range y) := matroid_indep_iff.mpr hy.to_subtype_range
  have h₂ : range y ⊆ M.closure (range x) := by
    rw [show M=matroid ℚ ℝ from rfl,matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp
      (isAlgebraic_algebraMap (⟨_,h i⟩ : IntermediateField.adjoin ℚ (range x)))
  obtain ⟨B,b⟩ := M.exists_isBasis (range x) (by simp [M,matroid_e])
  have hb := h₁.cardinalMk_le_isBasis b.isBasis_closure_right h₂
  rw [mk_range_eq _ hy.injective] at hb
  obtain ⟨f⟩ := show Nonempty (ι ↪ B) from hb
  let j := f.trans (Set.embeddingOfSubset _ _ b.subset)
  have hsur := rangeFactorization_surjective (f:=x)
  have hinj := hsur.bijective_of_nat_card_le (Nat.card_le_card_of_injective _ j.injective)
  have : Finite B := ((finite_range x).subset b.subset).to_subtype
  obtain rfl : B = range x := (finite_range x).eq_of_subset_of_card_le b.subset
    ((Nat.card_le_card_of_surjective _ hsur).trans (Nat.card_le_card_of_injective _ f.injective))
  exact .of_subtype_range (fun _ _ e=>hinj.1 (Subtype.ext e)) <|
    matroid_indep_iff.mp b.indep

end LineGuard
