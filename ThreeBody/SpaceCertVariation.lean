module

public import ThreeBody.SpaceCertificate

/-! # Tail and variation bounds for every compact interval of disk arguments -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {u t s q T ε : ℝ}
  {l r : ℚ} {N : ℕ}

lemma partialState_succ (a : ℕ → Sphere) (u : ℝ) (N : ℕ) :
    partialState a u (N+1) =
      a 0 + u • partialState (fun k => a (k+1)) u N := by
  rw [partialState, Finset.sum_range_succ', partialState, Finset.smul_sum]
  simp only [pow_zero,one_smul,pow_succ',mul_smul]
  exact add_comm _ _

lemma partialState_bound (ha : ∀ n, ‖a n‖ ≤ 3) (hu : |u| ≤ q) (hq : q < 1) (N : ℕ) :
    ‖partialState a u N‖ ≤ 3 / (1-q) := by
  have hq0 := (abs_nonneg u).trans hu
  have hd := sub_pos.mpr hq
  induction N generalizing a with
  | zero =>
    simp only [partialState,Finset.range_zero,Finset.sum_empty,norm_zero]
    positivity
  | succ N ih =>
    rw [partialState_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have hr := ih (a := fun k => a (k+1)) (fun k => ha _)
    refine (add_le_add (ha _) (mul_le_mul hu hr (norm_nonneg _) hq0)).trans ?_
    exact le_of_eq (by field_simp; ring)

lemma partialState_variation (ha : ∀ n, ‖a n‖ ≤ 3)
    (hu : |u| ≤ q) (ht : |t| ≤ q) (hq : q < 1) (N : ℕ) :
    ‖partialState a u N - partialState a t N‖ ≤ 3 * |u-t| / (1-q)^2 := by
  have hq0 := (abs_nonneg u).trans hu
  have hd := sub_pos.mpr hq
  induction N generalizing a with
  | zero =>
    simp only [partialState,Finset.range_zero,Finset.sum_empty,sub_self,norm_zero]
    positivity
  | succ N ih =>
    let b := fun k => a (k+1)
    have hb : ∀ k, ‖b k‖ ≤ 3 := fun k => ha _
    have he : partialState a u (N+1) - partialState a t (N+1) =
        u • (partialState b u N - partialState b t N) +
        (u-t) • partialState b t N := by
      rw [partialState_succ,partialState_succ]
      unfold b
      module
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul hu (ih hb) (norm_nonneg _) hq0)
      (mul_le_mul_of_nonneg_left (partialState_bound hb ht hq N) (abs_nonneg _))).trans ?_
    exact le_of_eq (by field_simp; ring)

lemma DiskData.tendsto (D : DiskData v a) (hu : |u| < 1) :
    Tendsto (partialState a u) atTop (𝓝 (v u)) := (D.series u hu).tendsto_sum_nat

lemma DiskData.variation (D : DiskData v a) (hu : |u| ≤ q)
    (ht : |t| ≤ q) (hq : q < 1) : ‖v u - v t‖ ≤ 3 * |u-t| / (1-q)^2 :=
  le_of_tendsto' ((D.tendsto (hu.trans_lt hq)).sub (D.tendsto (ht.trans_lt hq))).norm
    (partialState_variation D.coeff hu ht hq)

lemma DiskData.tail (D : DiskData v a) (hu : |u| ≤ q) (hq : q < 1) (N : ℕ) :
    ‖v u - partialState a u N‖ ≤ seriesRemainder q N := by
  rw [← dist_eq_norm, dist_comm, seriesRemainder]
  refine dist_le_of_le_geometric_of_tendsto q 3 hq ?_ (D.tendsto (hu.trans_lt hq)) N
  intro n
  rw [partialState,partialState,Finset.sum_range_succ,dist_self_add_right,norm_smul,
    Real.norm_eq_abs,abs_pow,mul_comm (3:ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu _) (D.coeff n)
    (norm_nonneg _) (pow_nonneg ((abs_nonneg _).trans hu) _)

lemma seriesRemainder_tendsto (hq0 : 0 ≤ q) (hq : q < 1) :
    Tendsto (seriesRemainder q) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 3 * q^n / (1-q)) atTop (𝓝 0)
  simpa only [mul_zero,zero_div] using
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul 3).div_const (1-q))

end ThreeBody.Space
