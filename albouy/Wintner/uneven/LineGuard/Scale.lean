module

public import LineGuard.Place
public import Mathlib.Data.Finset.Basic

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

/-! Projective normalization by valuation divisibility. -/

variable (A : ValuationSubring ℝ)

theorem pivot (u v : ℝ) :
    v/u ∈ A ∨ u/v ∈ A := by
  rcases A.mem_or_inv_mem (v/u) with h|h
  · exact .inl h
  · rw [inv_div] at h
    exact .inr h

private theorem scale_aux {ι : Type} (f : ι → ℝ) (s : Finset ι) :
    (∀ i ∈ s, f i = 0) ∨ ∃ j ∈ s, f j ≠ 0 ∧ ∀ i ∈ s, f i / f j ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s _ ih =>
    simp only [Finset.forall_mem_insert, Finset.exists_mem_insert]
    rcases ih with h|⟨j,hj,hne,h⟩
    · by_cases hk : f k=0
      · exact .inl ⟨hk,h⟩
      · refine .inr (.inl ⟨hk,by rw [div_self hk]; exact A.one_mem,fun i hi=>?_⟩)
        rw [h i hi,zero_div]
        exact A.zero_mem
    · by_cases hk : f k/f j ∈ A
      · exact .inr (.inr ⟨j,hj,hne,hk,h⟩)
      · have hu : f k ≠ 0 := by
          intro e
          apply hk
          rw [e,zero_div]
          exact A.zero_mem
        have hv := (pivot A (f j) (f k)).resolve_left hk
        refine .inr (.inl ⟨hu,by rw [div_self hu]; exact A.one_mem, fun i hi=>?_⟩)
        rw [← div_mul_div_cancel₀ hne]
        exact A.mul_mem _ _ (h i hi) hv

theorem scale {ι : Type} [Fintype ι] (f : ι → ℝ) (hn : ∃ i, f i ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∃ r : ι → FieldAt A, (∀ i, Over A (s*f i) (r i)) ∧
       ∃ j, r j = 1 := by
  classical
  obtain ⟨i,hi⟩:=hn
  obtain ⟨j,-,hj,h⟩ := (scale_aux A f Finset.univ).resolve_left
    (fun z=>hi (z _ (Finset.mem_univ _)))
  have h' : ∀ i, ∃ b, Over A ((f j)⁻¹*f i) b := by
    intro i
    rw [mul_comm,← div_eq_mul_inv, Over.iff]
    exact h i (Finset.mem_univ _)
  choose r hr using h'
  exact ⟨_,inv_ne_zero hj,r,hr,j,(hr j).eq Over.one (inv_mul_cancel₀ hj)⟩

end LineGuard
