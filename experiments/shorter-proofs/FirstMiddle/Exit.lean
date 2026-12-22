module

public import FirstMiddle.Rates

/-! # From the ordering of the sides to a regular exit

At a tie the sign of the relative strain rules out crossing in the
wrong direction. The shortest pair then turns monotonically. Its angular
impulse and the energy give a lower bound on all pair distances.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses}
section
variable {T t r : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

def imbalance (M : Masses) (Q V : Bodies E) :=
  (C M Q V - A M Q V) * √(area2 (x Q) (y M Q))

lemma imbalance_zero (M : Masses) (Q : Bodies E) : imbalance M Q 0 = 0 := by
  simp [imbalance,C,A,coeff,x,y,rightGap]

lemma torque_negative (M : Masses) (hq : triangle Q) (hg : gap Q < 0) :
    torque M Q < 0 := by
  obtain ⟨ha,_,hc⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have hw : ‖Q.2.1-Q.1‖ < ‖Q.2.2-Q.1‖ :=
    lt_of_pow_lt_pow_left₀ 2 hc.le (sub_neg.mp hg)
  have hn := (inv_lt_inv₀ (pow_pos hc 3) (pow_pos ha 3)).mpr (pow_lt_pow_left₀ hw ha.le (by decide))
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (div_pos (mul_pos M.grav M.h₁) (add_pos M.h₂ M.h₃)) (sub_neg.mpr hn))
    (sqrt_pos.mpr (positive M hq))

namespace Drop
variable (H : Drop M T q v)
include H

lemma imbalance_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => imbalance M (q s) (v s))
      ((crossForce M (q t)-along M (q t))*√(area2 (x (q t)) (y M (q t)))) t := by
  have hh := Ioo_subset_Icc_self ht
  obtain ⟨df,dg⟩ := axes_deriv M (H.speed t hh)
  obtain ⟨hv,hw⟩ := H.resolve hh
  have dr := root_deriv (v := fun s => x (v s)) df dg hv hw (positive M (H.rank t hh))
  convert! ((apex_riccati H.segment ht).sub (base_riccati H.segment ht)).mul dr using 1
  rw [Pi.sub_apply]
  ring

lemma pair_cont :
    ContinuousOn (fun s => imbalance M (q s) (v s)) (Icc 0 T) ∧
    ContinuousOn (fun s => impulse M (q s) (v s)) (Icc 0 T) := by
  have hq : ContinuousOn q (Icc 0 T) := fun s hs =>
    (H.speed s hs).continuousAt.continuousWithinAt
  obtain ⟨hx,hy⟩ := axes_cont M hq
  have hr : ContinuousOn (fun s => √(area2 (x (q s)) (y M (q s)))) (Icc 0 T) :=
    (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub ((hx.inner (𝕜 := ℝ) hy).pow 2)).sqrt
  constructor
  · exact ContinuousOn.mul (f := fun s => C M (q s) (v s) - A M (q s) (v s))
      (fun s hs => ((H.coefficients hs).2.2.sub (H.coefficients hs).1).continuousAt.continuousWithinAt) hr
  have hb : ContinuousOn (fun s => B M (q s) (v s)) (Icc 0 T) :=
    fun s hs => (H.coefficients hs).2.1.continuousAt.continuousWithinAt
  exact (hb.mul hr).congr (fun s hs => impulse_eq M (H.rank s hs) (v s))

theorem moves {r s : ℝ} (hm : M.m₁ ≤ M.m₃)
    (hr : 0 ≤ r) (hs : s ≤ T) (hrs : r < s)
    (hb : ∀ u ∈ Ioo r s, d23 (q u) < d12 (q u))
    (hg : ∀ u ∈ Ioo r s, gap (q u) < 0) :
    imbalance M (q r) (v r) < imbalance M (q s) (v s) ∧
    impulse M (q s) (v s) < impulse M (q r) (v r) := by
  have sub : Icc r s ⊆ Icc 0 T := Icc_subset_Icc hr hs
  have sub' : Ioo r s ⊆ Ioo 0 T := Ioo_subset_Ioo hr hs
  have hl := left_mem_Icc.mpr hrs.le
  have hh := right_mem_Icc.mpr hrs.le
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc r s) (H.pair_cont.1.mono sub) _ hl hh hrs
    rw [interior_Icc]
    intro u hu
    rw [(H.imbalance_deriv (sub' hu)).deriv]
    have ht := H.rank u (Ioo_subset_Icc_self (sub' hu))
    exact mul_pos (sub_pos.mpr (force_gap hm ht (hb u hu) (sub_neg.mp (hg u hu)).le))
      (sqrt_pos.mpr (positive M ht))
  apply strictAntiOn_of_deriv_neg (convex_Icc r s) (H.pair_cont.2.mono sub) _ hl hh hrs
  rw [interior_Icc]
  intro u hu
  rw [(H.segment.equations (sub' hu)).2.deriv]
  exact torque_negative M (H.rank u (Ioo_subset_Icc_self (sub' hu))) (hg u hu)

end Drop

lemma projection_rate (M : Masses) (Q V : Bodies E) :
    (M.m₂+M.m₃)*rate Q V =
      2*(⟪x V,y M Q⟫+⟪x Q,y M V⟫) + 2*(M.m₃-M.m₂)*⟪x V,x Q⟫ := by
  rw [rate,Round.r12,Round.r13,← gap_sum,← gap_sum,y_eq,y_eq]
  simp only [x,inner_sub_right,inner_add_left,inner_add_right,real_inner_smul_right,
    real_inner_comm (rightGap V) (leftGap Q),
    real_inner_comm (rightGap V) (rightGap Q)]
  ring

lemma tie_projection (M : Masses) (he : gap Q = 0) :
    2*⟪x Q,y M Q⟫ = -(M.m₃-M.m₂)*d23 Q := by
  rw [projection M Q,show d12 Q-d13 Q = 0 from he]
  ring

lemma tie_positive (M : Masses) (he : gap Q = 0) (hb : d23 Q < d12 Q) :
    0 < ‖y M Q‖^2+mass M*d23 Q+(M.m₃-M.m₂)*⟪x Q,y M Q⟫ := by
  have hv : y M Q + M.m₃ • x Q = (M.m₂+M.m₃) • (Q.1-Q.2.1) :=
    sub_add_cancel _ _
  have hy := congrArg (fun w => ‖w‖^2) hv
  have hp := add_pos M.h₂ M.h₃
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm (x Q) (y M Q),
    norm_smul,norm_smul,Real.norm_of_nonneg M.h₃.le,Real.norm_of_nonneg hp.le,
    norm_sub_rev Q.1 Q.2.1,mul_pow,mul_pow] at hy
  change ‖y M Q‖^2+2*(M.m₃*⟪x Q,y M Q⟫)+M.m₃^2*d23 Q =
    (M.m₂+M.m₃)^2*d12 Q at hy
  have hz : 0 ≤ d23 Q := sq_nonneg _
  have hk : 0 ≤ (M.m₂^2+4*M.m₂*M.m₃+M.m₃^2)*d23 Q := by
    have := M.h₂
    have := M.h₃
    positivity
  have h := tie_projection M he
  linarith only [hy,congrArg (M.m₂ * ·) h,congrArg ((M.m₃:ℝ) * ·) h,hk,
    mul_nonneg (mass_pos M).le hz,mul_lt_mul_of_pos_left hb (sq_pos_of_pos hp)]

lemma rate_at_tie (M : Masses) (he : gap Q = 0)
    (hu : x V = A M Q V • x Q + B M Q V • y M Q)
    (hw : y M V = (mass M * B M Q V) • x Q + C M Q V • y M Q) :
    (M.m₂+M.m₃)*rate Q V =
      2*B M Q V*(‖y M Q‖^2+mass M*d23 Q+(M.m₃-M.m₂)*⟪x Q,y M Q⟫) -
      (C M Q V-A M Q V)*(M.m₃-M.m₂)*d23 Q := by
  rw [projection_rate M Q V,hu,hw]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm (y M Q) (x Q),show ‖x Q‖^2 = d23 Q from rfl]
  have h := tie_projection M he
  rw [real_inner_comm (y M Q) (x Q)] at h
  linarith only [congrArg (A M Q V * ·) h,congrArg (C M Q V * ·) h]

theorem Drop.inward_tie (H : Drop M T q v) (ht : t ∈ Icc 0 T) (hm : M.m₂ ≤ M.m₃)
    (he : gap (q t) = 0) (hb : d23 (q t) < d12 (q t))
    (hc : 0 < imbalance M (q t) (v t)) (hj : impulse M (q t) (v t) < 0) :
    rate (q t) (v t) < 0 := by
  have ha := H.rank t ht
  rw [impulse_eq M ha] at hj
  have hi := neg_of_mul_neg_left hj (sqrt_nonneg _)
  have hh := pos_of_mul_pos_left hc (sqrt_nonneg _)
  apply neg_of_mul_neg_right _ (add_pos M.h₂ M.h₃).le
  rw [rate_at_tie M he (H.resolve ht).1 (H.resolve ht).2]
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hi)
    (tie_positive M he hb)).trans_le
    (mul_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hm)) (sq_nonneg _)))

lemma first_upcrossing {f : ℝ → ℝ} (hr : r < t) (hn : f r < 0) (hp : 0 ≤ f t)
    (hf : ContinuousOn f (Icc r t)) :
    ∃ s ∈ Ioc r t, f s = 0 ∧ (∀ u ∈ Ico r s, f u < 0) ∧
      ∀ d, HasDerivAt f d s → 0 ≤ d := by
  have hk := hf.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 0
  obtain ⟨s,⟨hs,hs'⟩,hm⟩ := hk.exists_isMinOn (f := id)
    ⟨t,right_mem_Icc.mpr hr.le,hp⟩ continuousOn_id
  change 0 ≤ f s at hs'
  have h : r < s := hs.1.lt_of_ne (fun he => by rw [← he] at hs';exact hn.not_ge hs')
  have hb (u : ℝ) (hu : u ∈ Ico r s) : f u < 0 := by
    by_contra! hz
    exact hu.2.not_ge (hm (show u ∈ Icc r t ∩ f ⁻¹' Ici 0 from
      ⟨⟨hu.1,hu.2.le.trans hs.2⟩,hz⟩))
  have hw := (hf s hs).mono (show Ico r s ⊆ Icc r t from fun _ hu =>
    ⟨hu.1,hu.2.le.trans hs.2⟩)
  have hz : f s = 0 := le_antisymm (le_of_tendsto
    (hw.mono_of_mem_nhdsWithin (Ico_mem_nhdsLT h))
    (eventually_of_mem (Ico_mem_nhdsLT h) fun _ hu => (hb _ hu).le)) hs'
  refine ⟨s,⟨h,hs.2⟩,hz,hb,?_⟩
  intro d hd
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s))
  filter_upwards [Ico_mem_nhdsLT h] with u hu
  rw [slope_def_field,hz,sub_zero]
  exact (div_pos_of_neg_of_neg (hb u hu) (sub_neg.mpr hu.2)).le

/-- The initial projection of body 2 onto side 1-3 lies beyond that
pair's center of mass toward body 3, which is at least as heavy as 1.
This protects the comparison between sides 2-3 and 1-2. -/
def Guard (M : Masses) (Q : Bodies E) :=
  M.m₁ ≤ M.m₃ ∧ M.m₂ ≤ M.m₃ ∧
    (M.m₃-M.m₁)*d13 Q < (M.m₁+M.m₃)*(d12 Q-d23 Q)

theorem Drop.guarded (H : Drop M T q v) (h : Guard M (q 0)) (ht : t ∈ Icc 0 T) :
    d23 (q t) < d12 (q t) := by
  have hh := H.cycle.reverse.keep_order (t := t) h.1
  simp only [Relabel.reverse,Relabel.next,Relabel.cycle,Relabel.flip,gap,d23,d12,d13,
    norm_sub_rev (q 0).1 (q 0).2.1,norm_sub_rev (q t).1 (q t).2.1] at hh
  exact sub_pos.mp (hh h.2.2 ht)

def Committed (M : Masses) (Q V : Bodies E) :=
  gap Q < 0 ∧ 0 ≤ imbalance M Q V ∧ impulse M Q V ≤ 0

theorem Drop.no_return (H : Drop M T q v) (hg : Guard M (q 0)) (hr : r ∈ Icc 0 T)
    (hc : Committed M (q r) (v r)) (ht : t ∈ Icc r T) : gap (q t) < 0 := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]; exact hc.1
  by_contra! hw
  have hf : ContinuousOn (fun u => gap (q u)) (Icc r t) := fun u hu =>
    (H.gap_deriv ⟨hr.1.trans hu.1,hu.2.trans ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he,hb,hd⟩ := first_upcrossing h hc.1 hw hf
  have hs' : s ∈ Icc 0 T := ⟨hr.1.trans hs.1.le,hs.2.trans ht.2⟩
  have hh := H.moves hg.1 hr.1 hs'.2 hs.1
    (fun u hu => H.guarded hg ⟨hr.1.trans hu.1.le,hu.2.le.trans hs'.2⟩)
    (fun u hu => hb u (Ioo_subset_Ico_self hu))
  exact (H.inward_tie hs' hg.2.1 he (H.guarded hg hs') (hc.2.1.trans_lt hh.1)
    (hh.2.trans_le hc.2.2)).not_ge (hd _ (H.gap_deriv hs'))

end

variable {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

/-! ## Distance and speed bounds -/

def allForces (M : Masses) := M.G*M.m₁*M.m₂+M.G*M.m₂*M.m₃+M.G*M.m₁*M.m₃
def leastMass (M : Masses) := min M.m₁ (min M.m₂ M.m₃)

lemma all_pos (M : Masses) : 0 < allForces M := by
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold allForces
  positivity

lemma least_pos (M : Masses) : 0 < leastMass M :=
  lt_min M.h₁ (lt_min M.h₂ M.h₃)

lemma binding_upper (M : Masses) (hq : triangle Q) (ha : d23 Q ≤ d12 Q)
    (hb : d23 Q ≤ d13 Q) : M.binding Q ≤ allForces M / ‖x Q‖ := by
  obtain ⟨_,hp,_⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have hg := M.grav
  have hx : ‖x Q‖ ≤ ‖Q.2.1-Q.1‖ := le_of_sq_le_sq ha (norm_nonneg _)
  have hy : ‖x Q‖ ≤ ‖Q.2.2-Q.1‖ := le_of_sq_le_sq hb (norm_nonneg _)
  rw [Masses.binding,allForces,add_div,add_div]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_left (by positivity) hp hx) le_rfl)
    (div_le_div_of_nonneg_left (by positivity) hp hy)

theorem Drop.speed_limit (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    M.spread (v t) * ‖x (q t)‖ ≤ 2 * allForces M := by
  have h := H.energy ht
  have hp := Sundman.binding_pos M (Sundman.ordinary_triangle M (H.rank 0 (left_mem_Icc.mpr H.time.le)))
  have hx : 0 < ‖x (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hb' := binding_upper M (H.rank t ht) ha hb
  rw [Masses.energyOf] at h
  rw [← le_div_iff₀ hx,mul_div_assoc]
  linarith only [h,hp,hb']

def pairWeight (M : Masses) := M.m₂*M.m₃/M.total
def clearance (M : Masses) (j : ℝ) := pairWeight M*j^2/(2*allForces M)

lemma weight_pos (M : Masses) : 0 < pairWeight M :=
  div_pos (mul_pos M.h₂ M.h₃) M.total_pos

lemma clearance_pos (M : Masses) {j : ℝ} (hj : j ≠ 0) : 0 < clearance M j :=
  div_pos (mul_pos (weight_pos M) (sq_pos_of_ne_zero hj)) (mul_pos (by norm_num) (all_pos M))

lemma pair_lower (M : Masses) (V : Bodies E) : pairWeight M * ‖x V‖^2 ≤ M.spread V := by
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have ht := M.total_pos
  simp only [pairWeight,x,rightGap,Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem impulse_sq (hq : triangle Q) (hs : ∀ u w, M.angular Q V u w = 0) :
    impulse M Q V ^ 2 + ⟪x V,x Q⟫^2 = ‖x Q‖^2 * ‖x V‖^2 := by
  have h := (components_eq hq hs).1
  rw [impulse_eq M hq,mul_pow,sq_sqrt (positive M hq).le,h,norm_add_sq_real]
  simp only [area2,inner_add_left,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,real_inner_self_eq_norm_sq,real_inner_comm (y M Q) (x Q)]
  ring

theorem Drop.pair_clearance (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    clearance M (impulse M (q t) (v t)) ≤ ‖x (q t)‖ := by
  have hp : 0 < ‖x (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hj := impulse_sq (H.rank t ht) (H.no_spin ht)
  have hk := H.speed_limit ht ha hb
  rw [clearance,div_le_iff₀ (mul_pos (by norm_num) (all_pos M))]
  calc
    _ ≤ pairWeight M*(‖x (q t)‖^2 * ‖x (v t)‖^2) := by
      rw [← hj]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (weight_pos M).le
    _ = ‖x (q t)‖*(pairWeight M * ‖x (v t)‖^2 * ‖x (q t)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pair_lower M (v t)) hp.le).trans hk) hp.le

theorem Drop.separation (H : Drop M T q v) (hg : Guard M (q 0)) (hr : r ∈ Icc 0 T)
    (hc : Committed M (q r) (v r)) (ht : t ∈ Icc r T) :
    clearance M (impulse M (q r) (v r)) ≤ ‖x (q t)‖ ∧
    d23 (q t) < d12 (q t) ∧ d12 (q t) < d13 (q t) := by
  have hh : t ∈ Icc 0 T := ⟨hr.1.trans ht.1,ht.2⟩
  have ha := H.guarded hg hh
  have hb := sub_neg.mp (H.no_return hg hr hc ht)
  refine ⟨?_,ha,hb⟩
  have hj : impulse M (q t) (v t) ≤ impulse M (q r) (v r) := by
    rcases ht.1.eq_or_lt with he|he
    · rw [he]
    exact (H.moves hg.1 hr.1 ht.2 he
      (fun u hu => H.guarded hg ⟨hr.1.trans hu.1.le,hu.2.le.trans ht.2⟩)
      (fun u hu => H.no_return hg hr hc ⟨hu.1.le,hu.2.le.trans ht.2⟩)).2.le
  apply le_trans _ (H.pair_clearance hh ha.le (ha.trans hb).le)
  have hsq := pow_le_pow_left₀ (neg_nonneg.mpr hc.2.2) (neg_le_neg hj) 2
  rw [neg_sq,neg_sq] at hsq
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (weight_pos M).le)
    (mul_pos (by norm_num) (all_pos M)).le

end ThreeBody.Release
