module

public import ThreeBody.ShapeDecay

/-! # Equilateral limiting shape at arbitrary masses and energy

The conclusion is in the three labeled, normalized squared distances,
and also in the disk coordinates of the first-alignment theorem.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace ThreeBody
open ThreeBody.Uniform
open Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T : ℝ} {Q : Bodies E} {q v : ℝ → Bodies E}

theorem Round.side_error (hq : triangle Q) :
    9*(d12 Q/sumSq Q-1/3)^2 ≤ 1-score Q ∧
    9*(d23 Q/sumSq Q-1/3)^2 ≤ 1-score Q ∧
    9*(d13 Q/sumSq Q-1/3)^2 ≤ 1-score Q := by
  have hs := sum_pos hq
  rw [score_eq hq,sub_sub_cancel]
  refine ⟨?_,?_,?_⟩
  · field_simp
    unfold sumSq
    linarith only [sq_nonneg (d23 Q-d13 Q)]
  · field_simp
    unfold sumSq
    linarith only [sq_nonneg (d13 Q-d12 Q)]
  field_simp
  unfold sumSq
  linarith only [sq_nonneg (d12 Q-d23 Q)]

namespace Fall
variable (H : Fall M T q v)
include H

lemma zero_size : Tendsto (fun u => M.spread (q u)) (𝓝[<] T) (𝓝 0) := by
  have hc : Continuous (M.spread (E := E)) := by unfold Masses.spread Masses.relative; fun_prop
  have he : M.spread (q T) = 0 := by simp [Masses.spread,Masses.relative,H.finish.1,H.finish.2]
  have hh := (hc.tendsto _).comp (end_tendsto H.time H.positions)
  rw [he] at hh
  exact hh

theorem deviation_limit : Tendsto (fun u => deviation (q u)) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨n,hn⟩ := M.exponent_exists (M.shapeScale (q 0) (v 0))
  have ht := left_mem_Ico.mpr H.time
  have hp := Sundman.size_pos M (Sundman.ordinary_triangle M (H.rank _ ht))
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [Ioo_mem_nhdsLT H.time] with t h
    exact ha.trans_le (dev_nonneg (H.rank _ (Ioo_subset_Ico_self h)))
  intro b hb
  have hh := H.zero_size.const_mul (deviation (q 0)^n)
  rw [mul_zero] at hh
  filter_upwards [Ioo_mem_nhdsLT H.time,hh.eventually
    (gt_mem_nhds (mul_pos (pow_pos hb n) hp))] with t h hu
  have hk := (H.shape_decay hn ht (Ioo_subset_Ico_self h) h.1.le).trans_lt hu
  by_contra! hg
  exact hk.not_ge (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hg n) hp.le)

theorem round_limit : Tendsto (fun u => score (q u)) (𝓝[<] T) (𝓝 1) := by
  have hh := (H.deviation_limit.add_const 1).inv₀ (by norm_num)
  rw [zero_add,inv_one] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsLT H.time] with t h
  have hs := (score_range (H.rank _ (Ioo_subset_Ico_self h))).1
  change (deviation (q t)+1)⁻¹ = score (q t)
  rw [deviation,div_add_one hs.ne',sub_add_cancel,one_div,inv_inv]

lemma ratio_limit {f : Bodies E → ℝ}
    (h : ∀ x, triangle x → 9*(f x/sumSq x-1/3)^2 ≤ 1-score x) :
    Tendsto (fun t => f (q t)/sumSq (q t)) (𝓝[<] T) (𝓝 (1/3)) := by
  have he := H.round_limit.const_sub 1
  rw [sub_self] at he
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [Ioo_mem_nhdsLT H.time,he.eventually (gt_mem_nhds (sq_pos_of_pos hε))]
    with t ht hh
  have hu := (h _ (H.rank _ (Ioo_subset_Ico_self ht))).trans_lt hh
  rw [Real.dist_eq]
  by_contra! hn
  have hk := pow_le_pow_left₀ hε.le hn 2
  rw [sq_abs] at hk
  linarith only [hk,hu,sq_nonneg ε]

theorem side_limits :
    Tendsto (fun t => d12 (q t)/sumSq (q t)) (𝓝[<] T) (𝓝 (1/3)) ∧
    Tendsto (fun t => d23 (q t)/sumSq (q t)) (𝓝[<] T) (𝓝 (1/3)) ∧
    Tendsto (fun t => d13 (q t)/sumSq (q t)) (𝓝[<] T) (𝓝 (1/3)) :=
  ⟨H.ratio_limit fun _ h => (side_error h).1,
    H.ratio_limit fun _ h => (side_error h).2.1,
    H.ratio_limit fun _ h => (side_error h).2.2⟩

theorem shape_limit : Tendsto (fun t => view (q t)) (𝓝[<] T) (𝓝 Shapes.pole) := by
  obtain ⟨ha,hb,hc⟩ := H.side_limits
  have hh := (hc.const_mul (3/2)).prodMk_nhds ((hb.sub ha).const_mul (√3/2))
  norm_num at hh
  exact hh.congr (fun t => (view_normalize (q t)).symm)

end Fall
end ThreeBody
