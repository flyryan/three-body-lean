module

public import ThreeBody.SignedTorque
public import ThreeBody.SpinClearance

/-! # Zero limiting angular impulse of the colliding pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Binary
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r u h d a b c k p l : ℝ} {q v : ℝ → Bodies E} {M : Masses} {Q V : Bodies E}

namespace EndPair
variable {D : Band} (H : EndPair D T q v)
include H

theorem inner_limit : Tendsto (fun s => ‖x (q s)‖) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨r,_,he⟩ := H.target
  have hz : ‖x (q T)‖ = 0 := congrArg (fun z : Triple => z.2.1) he
  have ht := end_tendsto H.time H.continuous
  exact hz ▸ (show Tendsto (fun s => ‖x (q s)‖) _ (𝓝 ‖x (q T)‖) from
    (show Continuous (fun y : Bodies E => ‖x y‖) by unfold x rightGap;fun_prop).continuousAt.tendsto.comp ht)

theorem impulse_limit :
    Tendsto (fun s => impulse D.M (q s) (v s)) (𝓝[<] T) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := lt_min D.margin_pos (clearance_pos D.M he.ne')
  filter_upwards [H.inner_limit.eventually (gt_mem_nhds hp),Ioo_mem_nhdsLT H.time] with s h hs
  have hw : ‖x (q s)‖ < D.margin := (lt_min_iff.mp h).1
  obtain ⟨ha,hc⟩ := H.outer (Ioo_subset_Icc_self hs)
  obtain ⟨u,hu,G⟩ := H.before (Ioo_subset_Ico_self hs)
  have hd := G.pair_clearance hu
    (pow_le_pow_left₀ (norm_nonneg _) (hw.le.trans ha) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hw.le.trans hc) 2)
  rw [Real.dist_eq,sub_zero]
  by_contra! HH
  have hk := pow_le_pow_left₀ he.le HH 2
  rw [sq_abs] at hk
  have hl : clearance D.M ε ≤ clearance D.M (impulse D.M (q s) (v s)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (weight_pos D.M).le)
      (mul_nonneg (by norm_num) (all_pos D.M).le)
  exact (lt_min_iff.mp h).2.not_ge (hl.trans hd)

theorem force_continuous (hu : u < T) :
    ContinuousOn (fun s => force D.M (q s)) (Icc 0 u) := by
  have hi : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc le_rfl hu.le
  have hc := H.continuous.mono hi
  have h₁ := ((hc.snd.snd.sub hc.fst).norm.pow 3).inv₀
    (fun s hs => (pow_pos (D.margin_pos.trans_le (H.outer (hi hs)).2) 3).ne')
  have h₂ := ((hc.snd.fst.sub hc.fst).norm.pow 3).inv₀
    (fun s hs => (pow_pos (D.margin_pos.trans_le (H.outer (hi hs)).1) 3).ne')
  exact continuousOn_const.mul (h₁.sub h₂)

lemma imbalance_impossible (ha : 0 < a) (hu : a ≤ u) (ht : u < T)
    (hn : ∀ s ∈ Icc 0 u, force D.M (q s) ≠ 0)
    (hi : ∀ s ∈ Icc 0 a, l ≤ |force D.M (q s)|)
    (hk : 0 < k) (hb : ∀ s ∈ Ioo u T, |force D.M (q s)| ≤ k) :
    l*a ≤ k*(T-u) := by
  by_contra! he
  obtain ⟨d,hd,hh⟩ := imbalance (A := fun s => √(sheet D.M (q s))) ha hu ht
    (show impulse D.M (q 0) (v 0) = 0 by rw [H.rest,impulse_zero])
    H.segment.continuous.2 (fun _ h => (H.segment.equations h).2)
    (fun _ ha _ hb hu => sqrt_le_sqrt ((area_decreases H.toContact).antitoneOn
      (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb) hu))
    (fun _ h => sqrt_pos.mpr (positive D.M (H.rank _ h))) (H.force_continuous ht) hn hi hk hb he
  have hw := ge_of_tendsto H.impulse_limit.abs
    (eventually_of_mem (Ico_mem_nhdsLT ht) (fun s h => hh s h))
  exact hd.not_ge (hw.trans_eq abs_zero)

end EndPair

end ThreeBody.Release.Binary
