module

public import ThreeBody.SpaceRarityDiscField

/-! # A lower bound from the orbit of a residue -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place
open Polynomial Function

/-- A nontrivial relation whose coefficients are fixed by an endomorphism
must vanish everywhere along the orbit of its root. -/
theorem period_bound {L : Type} [Field L] (φ : L →+* L) (x : L)
    {m : ℕ} (v : ℕ → L) (fixed : ∀ i ∈ Finset.range (m+1), φ (v i)=v i)
    (nontrivial : ∃ i ∈ Finset.range (m+1), v i≠0)
    (zero : (∑ i ∈ Finset.range (m+1), v i*x^i)=0) :
    minimalPeriod φ x≤m := by
  classical
  let p : L[X] := ∑ i ∈ Finset.range (m+1), C (v i)*Polynomial.X^i
  have hp : p≠0 := by
    obtain ⟨i,hi,hi₀⟩ := nontrivial
    have he : p.coeff i=v i := by
      unfold p
      rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,ite_eq_left hi]
    intro h
    exact hi₀ (he.symm.trans (by rw [h,coeff_zero]))
  have hd : p.natDegree≤m := natDegree_sum_le_of_forall_le _ _ (by
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have hv (j : ℕ) : (∑ i ∈ Finset.range (m+1), v i * (φ^[j] x)^i)=0 := by
    induction j with
    | zero => exact zero
    | succ j ih =>
      rw [iterate_succ_apply']
      have h := congrArg φ ih
      rw [map_sum,map_zero] at h
      refine (Finset.sum_congr rfl ?_).trans h
      intro i hi
      rw [map_mul,map_pow,fixed _ hi]
  let orbit := fun j : ℕ => φ^[j] x
  have hinj : Set.InjOn orbit (↑(Finset.range (minimalPeriod φ x))) :=
    fun _ ha _ hb => iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have hl : (Finset.image orbit (Finset.range (minimalPeriod φ x))).card ≤ p.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro y hy
    change y ∈ Finset.image orbit (Finset.range (minimalPeriod φ x)) at hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    apply (mem_roots hp).mpr
    unfold IsRoot
    simpa only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,orbit] using hv j
  rw [Finset.card_image_iff.mpr hinj,Finset.card_range] at hl
  exact hl.trans hd

end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
