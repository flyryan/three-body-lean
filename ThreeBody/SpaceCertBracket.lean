module

public import ThreeBody.SpaceCertVariation

/-! # Clock comparisons and a rational bracket independent of the clock derivative -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {u t s q T ε : ℝ}
  {l r : ℚ} {N : ℕ}

lemma edge_left (l r : ℚ) : |(l:ℝ)| ≤ edgeBound l r := le_max_left _ _
lemma edge_right (l r : ℚ) : |(r:ℝ)| ≤ edgeBound l r := le_max_right _ _
lemma edge_nonneg (l r : ℚ) : 0 ≤ edgeBound l r :=
  (abs_nonneg _).trans (edge_left l r)

lemma midArg_le (l r : ℚ) : |midArg l r| ≤ edgeBound l r := by
  unfold midArg
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp (edge_left l r)).1, (abs_le.mp (edge_left l r)).2,
    (abs_le.mp (edge_right l r)).1, (abs_le.mp (edge_right l r)).2]

lemma midArg_close (hl : (l:ℝ) ≤ u) (hr : u ≤ (r:ℝ)) :
    |u-midArg l r| ≤ (r:ℝ)-l := by
  unfold midArg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma sphere_height_sub (v w : Sphere) : |v.2.2 - w.2.2| ≤ ‖v-w‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_snd_le (v-w).2).trans (norm_snd_le _)

lemma sphere_time_sub (v w : Sphere) : |v.2.1 - w.2.1| ≤ ‖v-w‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le (v-w).2).trans (norm_snd_le _)

lemma residual_bound {z w : Sphere} {b : ℝ} (T : ℝ) (h : ‖z-w‖ ≤ b) :
    |timeResidual T z - timeResidual T w| ≤ (1+|T|)*b := by
  rw [timeResidual,timeResidual,sub_sub_sub_comm,← mul_sub,add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add ((sphere_time_sub _ _).trans h) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((sphere_height_sub _ _).trans h) (abs_nonneg _)

lemma residual_neg {z : Sphere} (hz : 0 < z.2.2) :
    timeResidual T z < 0 ↔ stamp z < T := by
  rw [timeResidual,sub_neg,stamp,inv_mul_lt_iff₀ hz,mul_comm T]

lemma residual_pos {z : Sphere} (hz : 0 < z.2.2) :
    0 < timeResidual T z ↔ T < stamp z := by
  rw [timeResidual,sub_pos,stamp,lt_inv_mul_iff₀ hz,mul_comm T]

lemma Certificate.straddle (H : Certificate a T ε l r N) (D : DiskData v a) :
    stamp (v l) < T ∧ T < stamp (v r) := by
  have h := H.inside
  rw [← residual_neg (D.positive _ ((edge_left _ _).trans_lt h)),
    ← residual_pos (D.positive _ ((edge_right _ _).trans_lt h))]
  constructor
  · have hs := abs_le.mp (residual_bound T (D.tail (edge_left l r) h N))
    linarith only [hs.2, H.before]
  · have hs := abs_le.mp (residual_bound T (D.tail (edge_right l r) h N))
    linarith only [hs.1, H.after]

theorem Certificate.bracket (H : Certificate a T ε l r N) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T) : (l:ℝ) < u ∧ u < (r:ℝ) := by
  have hs := H.straddle D
  rw [← ht] at hs
  have hm := D.clock.monotoneOn
  have hu' : u ∈ Ioo (-1:ℝ) 1 := abs_lt.mp hu
  refine ⟨lt_of_not_ge ?_,lt_of_not_ge ?_⟩
  · intro h
    exact hs.1.not_ge (hm hu' (abs_lt.mp ((edge_left _ _).trans_lt H.inside)) h)
  · intro h
    exact hs.2.not_ge (hm (abs_lt.mp ((edge_right _ _).trans_lt H.inside)) hu' h)

lemma DiskData.interval_error (D : DiskData v a) (hl : (l:ℝ) < u) (hr : u < (r:ℝ))
    (hq : edgeBound l r < 1) (N : ℕ) :
    ‖v u - midState a l r N‖ ≤ stateRadius l r N := by
  have hb : |u| ≤ edgeBound l r := abs_le.mpr
    ⟨(abs_le.mp (edge_left l r)).1.trans hl.le, hr.le.trans (abs_le.mp (edge_right l r)).2⟩
  have hv := D.variation hb (midArg_le l r) hq
  have hj : ‖v u - v (midArg l r)‖ ≤ stateVariation l r := by
    refine hv.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (midArg_close hl.le hr.le) (by norm_num)
  rw [stateRadius,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v (midArg l r)) _).trans
    (add_le_add hj (D.tail (midArg_le l r) hq N))

theorem Certificate.midpoint (H : Certificate a T ε l r N) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T) : ‖v u - midState a l r N‖ ≤ stateRadius l r N := by
  obtain ⟨hl,hr⟩ := H.bracket D hu ht
  exact D.interval_error hl hr H.inside N

end ThreeBody.Space
