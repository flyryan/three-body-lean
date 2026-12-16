module

public import ThreeBody.SpaceRarityCountDegree

/-! # Reduction of rational relations without a denominator hypothesis -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open IsLocalRing

namespace Place
open Polynomial
variable {V : ValuationSubring ℝ}

lemma normalize (V : ValuationSubring ℝ) {p : ℚ[X]} (hp : p≠0) :
    ∃ (a : ℕ → V) (j : ℕ), j ∈ Finset.range (p.natDegree+1) ∧
      a j=1 ∧ (∀ i ∈ Finset.range (p.natDegree+1), (a i:ℝ)=(↑(p.coeff i/p.coeff j):ℝ)) := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range (p.natDegree+1))
    (fun i => V.valuation (p.coeff i:ℝ)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have hu : (0:V.ValueGroup)<V.valuation (p.coeff j:ℝ) := by
    apply lt_of_lt_of_le _ (hmax p.natDegree (Finset.mem_range.mpr (by omega)))
    change 0<V.valuation (p.leadingCoeff:ℝ)
    exact pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr
      (by exact_mod_cast (leadingCoeff_ne_zero.mpr hp)))
  have hv : p.coeff j≠0 := by
    intro h
    simp [h] at hu
  have ha (i : ℕ) (hi : i∈Finset.range (p.natDegree+1)) :
      (↑(p.coeff i/p.coeff j):ℝ)∈V := by
    rw [Rat.cast_div,←V.valuation_le_one_iff,V.valuation.map_div,div_le_iff₀ hu,one_mul]
    exact hmax i hi
  let a (i : ℕ) : V :=
    if hi : i ∈ Finset.range (p.natDegree+1) then ⟨_,ha i hi⟩ else 0
  have he (i) (hi : i ∈ Finset.range (p.natDegree+1)) :
      (a i:ℝ)=(↑(p.coeff i/p.coeff j):ℝ) := by simp only [a,hi, ↓reduceDIte]
  exact ⟨a,j,hj,Subtype.ext (by rw [he j hj,div_self hv,Rat.cast_one];rfl),he⟩

lemma reduce {u : V} {p : ℚ[X]} (hp : p≠0) (he : aeval (u:ℝ) p=0) :
    ∃ a : ℕ → V, (∃ j ∈ Finset.range (p.natDegree+1), a j=1) ∧
      (∀ i ∈ Finset.range (p.natDegree+1), ∃ r : ℚ, (a i:ℝ)=r) ∧
      (∑ i ∈ Finset.range (p.natDegree+1), residue V (a i)*residue V u^i)=0 := by
  obtain ⟨a,j,hj,h₁,ha⟩ := normalize V hp
  refine ⟨a,⟨j,hj,h₁⟩,fun i hi => ⟨_,ha i hi⟩,?_⟩
  have h : (∑ i ∈ Finset.range (p.natDegree+1), a i*u^i:V)=0 := by
    apply Subtype.ext
    change V.toSubring.subtype _=V.toSubring.subtype 0
    rw [map_sum,map_zero,←zero_div (p.coeff j:ℝ),←he,aeval_eq_sum_range,Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [map_mul,map_pow,Algebra.smul_def]
    change (a i:ℝ)*(u:ℝ)^i=(p.coeff i:ℝ)*(u:ℝ)^i/(p.coeff j:ℝ)
    rw [ha i hi,Rat.cast_div,div_mul_eq_mul_div]
  simpa only [map_sum,map_mul,map_pow,map_zero] using congrArg (residue V) h

end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
