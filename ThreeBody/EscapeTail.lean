module

public import ThreeBody.EscapeClimb

/-! # A positive escape margin after the initial climb -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

lemma y_le_sep (x y : ℝ) : y ≤ sep x y := by
  apply le_of_sq_le_sq _ (show 0 ≤ sep x y from Real.sqrt_nonneg _)
  rw [sep_sq]
  exact le_add_of_nonneg_right (by positivity)

namespace Reference
variable (H : Reference a b Y Q h T)
include H

lemma tail_rate (ht : t ∈ Icc 0 T) (hy : 0 < Y t) :
    HasDerivAt (fun r => Q r^2 - 6/Y r)
      (6*a t^2*Q t*(1/Y t^2 - Y t/sep (a t) (Y t)^3)) t := by
  have := H.pos _ ht
  convert! ((H.dQ _ ht).pow 2).sub
    ((hasDerivAt_const t (6:ℝ)).div (H.dY _ ht) hy.ne') using 1
  norm_num
  field_simp
  ring

end Reference

namespace Rising
variable (H : Rising a b Y Q h T)
include H

/-- A Lyapunov estimate valid also when the base vanishes. -/
lemma tail_gain (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 t) (hy : 0 < Y u) :
    Q u^2 - 6/Y u ≤ Q t^2 - 6/Y t := by
  apply increasing (f := fun r => Q r^2 - 6/Y r) hu.2
  intro r hr
  have hi : r ∈ Icc 0 T := ⟨hu.1.trans hr.1,hr.2.trans ht.2⟩
  have hh := hy.trans_le (H.climb (Icc_subset_Icc_right ht.2 hu) hi hr.1)
  have := H.Q_pos hi
  have := H.pos _ hi
  refine ⟨_,H.tail_rate hi hh,mul_nonneg (by positivity) (sub_nonneg.mpr ?_)⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
  exact pow_le_pow_left₀ hh.le (y_le_sep _ _) 3

lemma tail_margin (ht : t ∈ Icc 0 T) (hy : 2/3 ≤ Y t) :
    6/Y t + marginQ < Q t^2 := by
  have hv : (2:ℝ)/3 ∈ Icc (Y 0) (Y t) := ⟨H.Y0.trans_le (by norm_num),hy⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1
    (H.Yc.mono (Icc_subset_Icc_right ht.2)) hv
  have h₁ := (H.initial (Icc_subset_Icc_right ht.2 hu) he.le).cut_speed
    (right_mem_Icc.mpr hu.1)
  have h₂ := H.tail_gain ht hu (by rw [he]; norm_num)
  rw [he] at h₂
  linarith only [h₁,h₂]

lemma speed_sq (ht : t ∈ Icc 0 T) : marginQ < Q t^2 := by
  rcases le_total (Y t) (2/3) with h|h
  · linarith only [(H.initial ht h).cut_speed (right_mem_Icc.mpr ht.1)]
  have := H.height ht
  exact (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 6/Y t)).trans_lt (H.tail_margin ht h)

lemma strictly_up (ht : t ∈ Icc 0 T) : 1/3 < Q t := by
  apply (sq_lt_sq₀ (by norm_num) (H.Q_pos ht).le).mp
  exact lt_trans (by norm_num [marginQ]) (H.speed_sq ht)

end Rising

namespace Reference
variable (H : Reference a b Y Q h T)
include H

/-- The speed test closes by continuous induction without assuming
how many binary contacts have occurred. -/
theorem rising : Rising a b Y Q h T := by
  refine ⟨H,maintain H.Qc (by rw [H.Q0]; norm_num) ?_⟩
  intro u hu hp
  have G : Rising a b Y Q h u := ⟨H.prefix hu.2.le,hp⟩
  have hq := G.strictly_up (right_mem_Icc.mpr hu.1)
  have hc := (H.dQ _ (Ico_subset_Icc_self hu)).continuousAt
  exact ((hc.tendsto.eventually (lt_mem_nhds hq)).filter_mono nhdsWithin_le_nhds).mono
    (fun _ h => le_of_lt h)

end Reference

end ThreeBody.Release.Escape
