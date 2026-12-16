module

public import ThreeBody.SpaceRarityPrimeDegree

/-! # Converting an offset polynomial into a mass-ratio polynomial -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Polynomial

/-- Exchange the offset r and mass ratio 11/r without extending the field. -/
def exchange (p : ℚ[X]) :=
  ∑ i ∈ Finset.range (p.natDegree+1),
    C (p.coeff i*11^i)*Polynomial.X^(p.natDegree-i)

lemma exchange_bound (p : ℚ[X]) : (exchange p).natDegree≤p.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

lemma exchange_ne {p : ℚ[X]} (hp : p≠0) : exchange p≠0 := by
  have h : (exchange p).coeff 0=p.leadingCoeff*11^p.natDegree := by
    unfold exchange
    rw [finsetSum_coeff,Finset.sum_eq_single p.natDegree]
    · rw [Nat.sub_self,coeff_C_mul_X_pow,ite_eq_left rfl]
      rfl
    · intro i hi he
      simp only [Finset.mem_range] at hi
      rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]
    intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim
  intro he
  rw [he,coeff_zero] at h
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ (by norm_num))).symm h

lemma exchange_vanishes {p : ℚ[X]} {x : ℝ} (hx : x≠0)
    (h : aeval x p=0) : aeval (11/x) (exchange p)=0 := by
  rw [aeval_eq_sum_range] at h
  unfold exchange
  rw [map_sum,←mul_zero ((11/x)^p.natDegree),←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,aeval_C,map_pow,aeval_X,Algebra.smul_def,map_mul,map_pow,map_ofNat]
  have h₁ := Finset.mem_range.mp hi
  conv_rhs => lhs; rw [←Nat.sub_add_cancel (show i≤p.natDegree by omega),pow_add]
  simp only [div_pow]
  field_simp

theorem exchange_degree {x : ℝ} (hx : x≠0) (ha : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (11/x) ∧ (minpoly ℚ (11/x)).natDegree=(minpoly ℚ x).natDegree := by
  have ht := exchange_ne (minpoly.ne_zero ha.isIntegral)
  have hv := exchange_vanishes hx (minpoly.aeval ℚ x)
  have hb : IsAlgebraic ℚ (11/x) := ⟨_,ht,hv⟩
  refine ⟨hb,le_antisymm
    ((natDegree_le_of_dvd (minpoly.dvd ℚ _ hv) ht).trans (exchange_bound _)) ?_⟩
  have hs := exchange_vanishes (div_ne_zero (by norm_num) hx) (minpoly.aeval ℚ (11/x))
  rw [div_div_cancel₀ (by norm_num)] at hs
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ _ hs) (exchange_ne
    (minpoly.ne_zero hb.isIntegral))).trans (exchange_bound _)

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
