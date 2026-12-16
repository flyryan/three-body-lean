module

public import ThreeBody.SpatialRadialLimitRelations

/-! # Strict nonvanishing of all even coefficients of degree at least four -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
namespace ContactSeries.Lift
namespace RadialLimit
open Program
variable {n k : ℕ}

lemma signs (hn : 0<n) : F n≤0 ∧ 0≤B n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n≤2
    · interval_cases n <;> norm_num [start_F.1,start_F.2,start_B.1,start_B.2]
    have hh : 0≤mid B B n := by
      refine Finset.sum_nonneg fun j hj => ?_
      have := Finset.mem_range.mp hj
      exact mul_nonneg (ih _ (by omega) (by omega)).2 (ih _ (by omega) (by omega)).2
    have hg : mid F B n≤0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have := Finset.mem_range.mp hj
      exact mul_nonpos_of_nonpos_of_nonneg (ih _ (by omega) (by omega)).1
        (ih _ (by omega) (by omega)).2
    have hd : 0<(n:ℝ)*(n+1)-6 := by
      have ht : (3:ℝ)≤n := by exact_mod_cast (show 3≤n by omega)
      nlinarith
    have hf : 0≤-F n := nonneg_of_mul_nonneg_right (by
      rw [central hn]
      linarith only [hh,hg]) hd
    exact ⟨by linarith only [hf],by rw [product hn];linarith only [hf,hg]⟩

lemma positive (hn : 0<n) (he : n%2=0) : 0<B n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ht : n=2
    · subst n
      rw [start_B.2]
      norm_num
    have hb := ih (n-2) (by omega) (by omega) (by omega)
    have hg : mid F B n<0 := by
      refine Finset.sum_neg' (fun j hj => ?_) ⟨1,Finset.mem_range.mpr (by omega),?_⟩
      · have := Finset.mem_range.mp hj
        exact mul_nonpos_of_nonpos_of_nonneg (signs (by omega)).1 (signs (by omega)).2
      change F 2*B (n-2)<0
      rw [start_F.2]
      exact mul_neg_of_neg_of_pos (by norm_num) hb
    rw [product hn]
    linarith only [hg,(signs hn).1]

theorem nonvanishing (hn : 4≤n) (he : n%2=0) : record limit n≠0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk,add_comm,get]
  by_cases ht : k=2
  · rw [ht,prescribed]
    norm_num
  intro hz
  have hb := area_rule ht
  rw [hz,mul_zero] at hb
  have hv : 0<B k := by
    by_cases ha : k=0
    · rw [ha,B_zero];norm_num
    exact positive (by omega) (by omega)
  linarith only [hv,hb]

end RadialLimit
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
