module

public import FirstMiddle.Axis
public import FirstMiddle.Flow


/-! # Releasing the triangle from rest

For a pair chosen as the base, the side comparison is a sign test on a
projection. Cycling the labels turns this into a statement about all three
lengths. In the unequal case we will start at a tie and move the apex.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Relabel
variable {E : Type*}

def cycle (Q : Bodies E) : Bodies E := (Q.2.1,Q.2.2,Q.1)
def flip (Q : Bodies E) : Bodies E := (Q.1,Q.2.2,Q.2.1)
def next (M : Masses) : Masses :=
  ⟨M.m₂,M.m₃,M.m₁,M.G,M.h₂,M.h₃,M.h₁,M.grav⟩
def reverse (M : Masses) : Masses :=
  ⟨M.m₁,M.m₃,M.m₂,M.G,M.h₁,M.h₃,M.h₂,M.grav⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V : Bodies E} {M : Masses} {T : ℝ} {q v : ℝ → Bodies E} {b : E}

lemma cycle_rank (h : triangle Q) : triangle (cycle Q) := by
  have h₁ : leftGap (cycle Q) = rightGap Q := rfl
  have h₂ : rightGap (cycle Q) = -(leftGap Q+rightGap Q) := by
    rw [gap_sum,neg_sub]
    rfl
  unfold triangle Variational.independent at *
  rw [h₁,h₂,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_comm (rightGap Q) (leftGap Q)]
  rw [real_inner_comm (rightGap Q) (leftGap Q)] at h
  linarith only [h]

lemma flip_rank (h : triangle Q) : triangle (flip Q) := by
  have h₁ : leftGap (flip Q) = leftGap Q+rightGap Q := by rw [gap_sum];rfl
  have h₂ : rightGap (flip Q) = -rightGap Q := by unfold rightGap flip; simp
  unfold triangle Variational.independent at *
  rw [h₁,h₂,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_left,
    real_inner_self_eq_norm_sq]
  linarith only [h]

lemma pull_swap (x y : E) : pull (x-y) = -pull (y-x) := by
  rw [← neg_sub y x,pull,norm_neg,smul_neg,pull]

theorem cycle_accel (M : Masses) (Q : Bodies E) :
    cycle (M.accel Q) = (next M).accel (cycle Q) := by
  simp only [cycle,next,Masses.accel,pull_swap Q.1 Q.2.2,pull_swap Q.1 Q.2.1]
  ext <;> module

theorem flip_accel (M : Masses) (Q : Bodies E) :
    flip (M.accel Q) = (reverse M).accel (flip Q) := by
  simp only [flip,reverse,Masses.accel,pull_swap Q.2.1 Q.2.2]
  ext <;> module

end ThreeBody.Relabel

namespace ThreeBody.Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def r12 (Q V : Bodies E) := ⟪leftGap Q,leftGap V⟫
def r13 (Q V : Bodies E) := ⟪Q.2.2-Q.1,V.2.2-V.1⟫
end ThreeBody.Round

namespace ThreeBody.Release
open ThreeBody.Uniform Axis ThreeBody.Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {T t s c : ℝ} {q v : ℝ → Bodies E}

abbrev State (E : Type*) := Bodies E × Bodies E

def field (M : Masses) (z : State E) : State E := (z.2,M.accel z.1)

lemma pull_smooth {g : Bodies E → E} (hg : ContDiffAt ℝ 1 g Q) (hn : 0 < ‖g Q‖) :
    ContDiffAt ℝ 1 (fun q => pull (g q)) Q := by
  have h := ((hg.norm ℝ (norm_pos_iff.mp hn)).pow 3).inv (pow_ne_zero 3 hn.ne')
  exact h.smul hg

theorem accel_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 M.accel Q := by
  unfold Sundman.ordinary Gaps.regular at h
  rw [gap_sum] at h
  have a := pull_smooth (g := fun q : Bodies E => q.2.1-q.1) (Q := Q) (by fun_prop) h.1
  have b := pull_smooth (g := fun q : Bodies E => q.2.2-q.2.1) (Q := Q) (by fun_prop) h.2.1
  have c := pull_smooth (g := fun q : Bodies E => q.2.2-q.1) (Q := Q) (by fun_prop) h.2.2
  unfold Masses.accel
  fun_prop

theorem field_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 (field M) (Q,V) :=
  contDiffAt_snd.prodMk ((accel_regular M h).comp (Q,V) contDiffAt_fst)

theorem field_smooth (M : Masses) (hq : triangle Q) : ContDiffAt ℝ 1 (field M) (Q,V) := by
  exact field_regular M (Sundman.ordinary_triangle M hq)

theorem nearby_triangle (hq : triangle Q) : ∀ᶠ q in 𝓝 Q, triangle q := by
  unfold triangle Variational.independent leftGap rightGap at *
  exact (show Continuous (fun q : Bodies E =>
    ‖q.2.1-q.1‖^2 * ‖q.2.2-q.2.1‖^2 - ⟪q.2.1-q.1,q.2.2-q.2.1⟫^2) by
      fun_prop).continuousAt.eventually (lt_mem_nhds hq)

theorem from_rest [CompleteSpace E] (M : Masses) (hq : triangle Q)
    {P : State E → Prop} (hp : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), P z) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ X in 𝓝 Q, ∃ q v : ℝ → Bodies E, q 0 = X ∧ Drop M T q v ∧
      ∀ t ∈ Icc 0 T, P (q t,v t) := by
  have hq' : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), triangle z.1 :=
    (continuous_fst.tendsto (Q,(0:Bodies E))).eventually (nearby_triangle hq)
  obtain ⟨T,hT,h⟩ := flow_near (field_smooth M hq) (hq'.and hp)
  have hpair : Tendsto (fun X : Bodies E => (X,(0:Bodies E))) (𝓝 Q) (𝓝 (Q,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨T,hT,?_⟩
  filter_upwards [hpair.eventually h] with X hX
  obtain ⟨z,hz,hz'⟩ := hX
  exact ⟨fun t => (z t).1,fun t => (z t).2,congrArg Prod.fst hz,
    ⟨hT,congrArg Prod.snd hz,fun t ht => (hz' t ht).1.1,
      fun t ht => (hz' t ht).2.fst,fun t ht => (hz' t ht).2.snd⟩,
    fun t ht => (hz' t ht).1.2⟩

namespace Drop
variable (H : Drop M T q v)
include H

theorem segment : Axis.Segment M T q v :=
  ⟨fun t ht => (H.speed t (Ico_subset_Icc_self ht)).continuousAt.continuousWithinAt,
    fun t ht => (H.newton t (Ico_subset_Icc_self ht)).continuousAt.continuousWithinAt,
    fun t ht => H.rank t (Ico_subset_Icc_self ht),
    fun t ht => H.speed t (Ioo_subset_Icc_self ht),
    fun t ht => H.newton t (Ioo_subset_Icc_self ht),
    fun _ ht => H.no_spin (Ioo_subset_Icc_self ht)⟩

theorem cycle : Drop (Relabel.next M) T (fun t => Relabel.cycle (q t))
    (fun t => Relabel.cycle (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => Relabel.cycle_rank (H.rank t h),?_,?_⟩
  · intro a ha
    have hh := H.speed a ha
    exact hh.snd.fst.prodMk (hh.snd.snd.prodMk hh.fst)
  intro a ha
  rw [← Relabel.cycle_accel]
  have hh := H.newton a ha
  exact hh.snd.fst.prodMk (hh.snd.snd.prodMk hh.fst)

theorem reverse : Drop (Relabel.reverse M) T (fun t => Relabel.flip (q t))
    (fun t => Relabel.flip (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => Relabel.flip_rank (H.rank t h),?_,?_⟩
  · intro a ha
    have hh := H.speed a ha
    exact hh.fst.prodMk (hh.snd.snd.prodMk hh.snd.fst)
  intro a ha
  rw [← Relabel.flip_accel]
  have hh := H.newton a ha
  exact hh.fst.prodMk (hh.snd.snd.prodMk hh.snd.fst)

end Drop

/-! ## Side comparisons -/

def gap (Q : Bodies E) := d12 Q - d13 Q
def rate (Q V : Bodies E) := 2*(r12 Q V-r13 Q V)
def curvature (M : Masses) (Q V : Bodies E) := 2*gap V+rate Q (M.accel Q)

lemma rate_rest (Q : Bodies E) : rate Q 0 = 0 := by simp [rate,r12,r13,leftGap]
lemma curvature_rest (M : Masses) (Q : Bodies E) : curvature M Q 0 = rate Q (M.accel Q) := by
  simp [curvature,gap,d12,d13]

omit [InnerProductSpace ℝ E] in
lemma gap_cont : Continuous (gap (E := E)) := by unfold gap d12 d13; fun_prop

lemma curvature_cont (M : Masses) (hq : triangle Q) (V : Bodies E) :
    ContinuousAt (fun z : State E => curvature M z.1 z.2) (Q,V) := by
  have ha : ContinuousAt (fun z : State E => M.accel z.1) (Q,V) :=
    (field_smooth M hq (V := V)).continuousAt.snd
  unfold curvature gap d12 d13 rate r12 r13 leftGap
  fun_prop

lemma arms_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => (q s).2.1-(q s).1) (V.2.1-V.1) t ∧
    HasDerivAt (fun s => (q s).2.2-(q s).1) (V.2.2-V.1) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) V.1 t := h.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) V.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) V.2.2 t := h.snd.snd
  exact ⟨h₂.sub h₁,h₃.sub h₁⟩

lemma Drop.gap_deriv (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => gap (q s)) (rate (q t) (v t)) t := by
  have d := arms_deriv (H.speed t ht)
  convert! d.1.norm_sq.sub d.2.norm_sq using 1
  simp only [rate,r12,r13,leftGap]
  ring

lemma Drop.rate_deriv (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => rate (q s) (v s)) (curvature M (q t) (v t)) t := by
  have d := arms_deriv (H.speed t ht)
  have a := arms_deriv (H.newton t ht)
  convert! (((d.1.inner ℝ a.1).sub
    (d.2.inner ℝ a.2)).const_mul 2) using 1
  simp only [curvature,rate,gap,r12,r13,leftGap,d12,d13,real_inner_self_eq_norm_sq]
  ring

/-- At equal arms only the difference of the base masses survives.
All quantities are in physical time. -/
theorem equal_arms (M : Masses) (he : ‖Q.2.1-Q.1‖ = ‖Q.2.2-Q.1‖) :
    curvature M Q 0 = M.G*(M.m₃-M.m₂)*d23 Q*
      ((‖Q.2.1-Q.1‖^3)⁻¹-(‖Q.2.2-Q.2.1‖^3)⁻¹) := by
  rw [curvature_rest,rate,r12,r13]
  have hb : Q.2.2-Q.2.1 = (Q.2.2-Q.1)-(Q.2.1-Q.1) := by abel
  unfold leftGap Masses.accel pull d23
  rw [hb]
  generalize Q.2.1-Q.1 = u, Q.2.2-Q.1 = w at he ⊢
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,inner_neg_right,
    real_inner_self_eq_norm_sq,real_inner_comm w u,norm_sub_sq_real,he]
  ring

lemma offset_cont (M : Masses) (hq : triangle Q) : ContinuousAt (offset M) Q := by
  have hx : Continuous (x (E := E)) := by unfold x rightGap; fun_prop
  have hy : Continuous (y (E := E) M) := by unfold y; fun_prop
  exact ((hx.inner (𝕜 := ℝ) hy).continuousAt).div
    ((((hx.norm.pow 2).mul (hy.norm.pow 2)).sub ((hx.inner (𝕜 := ℝ) hy).pow 2)).sqrt.continuousAt)
    (sqrt_pos.mpr (positive M hq)).ne'

theorem offset_iff (M : Masses) (hq : triangle Q) :
    0 < offset M Q ↔ (M.m₃-M.m₂)*d23 Q < (M.m₂+M.m₃)*gap Q := by
  rw [offset,shear,lt_div_iff₀ (sqrt_pos.mpr (positive M hq)),zero_mul,gap]
  constructor <;> intro h <;> linarith only [projection M Q,h]

lemma impulse_zero (M : Masses) (Q : Bodies E) : impulse M Q 0 = 0 := by
  simp [impulse,momentum,turn,x,rightGap]

theorem Drop.outward (H : Drop M T q v) (hm : M.m₂ ≤ M.m₃)
    (hf : 0 < offset M (q 0)) (ht : t ∈ Icc 0 T) : offset M (q 0) ≤ offset M (q t) := by
  have hh : 0 ≤ impulse M (q 0) (v 0) := by rw [H.rest,impulse_zero]
  rcases ht.2.eq_or_lt with he|he
  · subst t
    have hq := H.speed T ht
    have hl : ContinuousAt (fun a => offset M (q a)) T :=
      (offset_cont M (H.rank T ht)).comp hq.continuousAt
    exact ge_of_tendsto (hl.continuousWithinAt (s := Iio T))
      (eventually_of_mem (Ico_mem_nhdsLT H.time) fun _ h =>
        H.segment.outward hm hf hh h)
  exact H.segment.outward hm hf hh ⟨ht.1,he⟩

/-- Even for unequal masses there is a region in which the two arms
cannot exchange order before the first alignment. -/
theorem Drop.keep_order (H : Drop M T q v) (hm : M.m₂ ≤ M.m₃)
    (h : (M.m₃-M.m₂)*d23 (q 0) < (M.m₂+M.m₃)*gap (q 0)) (ht : t ∈ Icc 0 T) :
    0 < gap (q t) := by
  have hh := (offset_iff M (H.rank 0 (left_mem_Icc.mpr H.time.le))).mpr h
  have hp := (offset_iff M (H.rank t ht)).mp (hh.trans_le (H.outward hm hh ht))
  have hzero : 0 ≤ (M.m₃-M.m₂)*d23 (q t) := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _)
  exact pos_of_mul_pos_right (hzero.trans_lt hp) (add_pos M.h₂ M.h₃).le

theorem Drop.equal_order (H : Drop M T q v) (hm : M.m₂ = M.m₃)
    (h : 0 < gap (q 0)) (ht : t ∈ Icc 0 T) : 0 < gap (q t) :=
  H.keep_order hm.le (by rw [hm,sub_self,zero_mul]; exact mul_pos (add_pos M.h₃ M.h₃) h) ht

theorem Drop.order_product (H : Drop M T q v) (hm : M.m₂ = M.m₃)
    (h : gap (q 0) ≠ 0) (ht : t ∈ Icc 0 T) : 0 < gap (q 0)*gap (q t) := by
  rcases h.lt_or_gt with h|h
  · have he (X : Bodies E) : gap (Relabel.flip X) = -gap X := by
      simp [gap,d12,d13,Relabel.flip]
    have hi := H.reverse.equal_order (show (Relabel.reverse M).m₂ =
      (Relabel.reverse M).m₃ from hm.symm) (by rw [he];exact neg_pos.mpr h) ht
    rw [he] at hi
    exact mul_pos_of_neg_of_neg h (neg_pos.mp hi)
  exact mul_pos h (H.equal_order hm h ht)

def scalene (Q : Bodies E) :=
  d12 Q ≠ d13 Q ∧ d12 Q ≠ d23 Q ∧ d13 Q ≠ d23 Q

/-- The three unordered comparisons, using squared lengths. A positive
product means that the same member of the pair is longer at both times. -/
def SameOrder (X Y : Bodies E) :=
  0 < gap X*gap Y ∧
  0 < (d23 X-d12 X)*(d23 Y-d12 Y) ∧
  0 < (d13 X-d23 X)*(d13 Y-d23 Y)

omit [InnerProductSpace ℝ E] in
lemma cycle_sides (Q : Bodies E) :
    d12 (Relabel.cycle Q) = d23 Q ∧ d23 (Relabel.cycle Q) = d13 Q ∧
    d13 (Relabel.cycle Q) = d12 Q := by
  unfold Relabel.cycle d12 d13 d23
  simp only [norm_sub_rev Q.1 Q.2.2,norm_sub_rev Q.1 Q.2.1,and_self]

omit [InnerProductSpace ℝ E] in
lemma cycle_scalene (h : scalene Q) : scalene (Relabel.cycle Q) := by
  obtain ⟨a,b,c⟩ := cycle_sides Q
  rw [scalene,a,b,c]
  exact ⟨h.2.1.symm,h.2.2.symm,h.1⟩

omit [InnerProductSpace ℝ E] in
lemma gap_cycle (Q : Bodies E) : gap (Relabel.cycle Q) = d23 Q-d12 Q := by
  rw [gap,(cycle_sides Q).1,(cycle_sides Q).2.2]

omit [InnerProductSpace ℝ E] in
lemma gap_twice (Q : Bodies E) : gap (Relabel.cycle (Relabel.cycle Q)) = d13 Q-d23 Q := by
  rw [gap_cycle,(cycle_sides Q).2.1,(cycle_sides Q).1]

/-- The positive direction holds also in higher-dimensional spaces. -/
theorem Drop.same_order (H : Drop M T q v) (he : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (h : scalene (q 0)) (ht : t ∈ Icc 0 T) : SameOrder (q 0) (q t) := by
  have h₀ := H.order_product he.2 (sub_ne_zero.mpr h.1) ht
  have h₁ := H.cycle.order_product (he.1.trans he.2).symm
    (sub_ne_zero.mpr (cycle_scalene h).1) ht
  have h₂ := H.cycle.cycle.order_product he.1
    (sub_ne_zero.mpr (cycle_scalene (cycle_scalene h)).1) ht
  rw [gap_cycle,gap_cycle] at h₁
  rw [gap_twice,gap_twice] at h₂
  exact ⟨h₀,h₁,h₂⟩

/-! ## Perturbing a tie -/

variable {b : ℝ}

lemma compare_zero {f g : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hd : ∀ u ∈ Icc 0 T, HasDerivAt f (g u) u)
    (hg : ∀ u ∈ Icc 0 T, 0 ≤ g u) : f 0 ≤ f t :=
  mono_closed (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
    (fun u hu => hg u (Ioo_subset_Icc_self hu))
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

theorem Drop.rate_bound (H : Drop M T q v)
    (h : ∀ u ∈ Icc 0 T, c ≤ s*curvature M (q u) (v u)) (ht : t ∈ Icc 0 T) :
    c*t ≤ s*rate (q t) (v t) := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivAt (fun w => s*rate (q w) (v w) - c*w)
        (s*curvature M (q u) (v u) - c) u := by
    convert! ((H.rate_deriv hu).const_mul s).sub ((hasDerivAt_id' u).const_mul c) using 1
    ring
  have hw := compare_zero ht hd (fun u hu => sub_nonneg.mpr (h u hu))
  simpa [H.rest,rate_rest] using hw

theorem Drop.gap_bound (H : Drop M T q v)
    (h : ∀ u ∈ Icc 0 T, c ≤ s*curvature M (q u) (v u)) (ht : t ∈ Icc 0 T) :
    s*gap (q 0) + c*t^2/2 ≤ s*gap (q t) := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivAt (fun w => s*gap (q w) - c*w^2/2) (s*rate (q u) (v u) - c*u) u := by
    convert! ((H.gap_deriv hu).const_mul s).sub
      ((((hasDerivAt_id' u).pow 2).const_mul c).div_const 2) using 1
    norm_num
    ring
  have hw := compare_zero ht hd (fun u hu => sub_nonneg.mpr (H.rate_bound h hu))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div,sub_zero] at hw
  linarith only [hw]

def base (Q : Bodies E) := d23 Q - d12 Q

lemma force_order {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (hn : d^2-r^2 ≠ 0) :
    0 < (d^2-r^2)*((r^3)⁻¹-(d^3)⁻¹) := by
  rcases lt_or_gt_of_ne (show d ≠ r from fun h => hn (by rw [h,sub_self])) with h|h
  · exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (pow_lt_pow_left₀ h hd.le (by decide)))
      (sub_neg.mpr ((inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (pow_lt_pow_left₀ h hd.le (by decide))))
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ h hr.le (by decide)))
    (sub_pos.mpr ((inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (pow_lt_pow_left₀ h hr.le (by decide))))

theorem signed_curvature (hm : M.m₂ ≠ M.m₃) (hq : triangle Q)
    (he : gap Q = 0) (hb : base Q ≠ 0) :
    0 < ((M.m₃-M.m₂)*base Q)*curvature M Q 0 := by
  have hg := Sundman.ordinary_triangle M hq
  have hr : 0 < ‖Q.2.1-Q.1‖ := hg.1
  have hd : 0 < ‖Q.2.2-Q.2.1‖ := hg.2.1
  have h : ‖Q.2.1-Q.1‖ = ‖Q.2.2-Q.1‖ := by
    unfold gap d12 d13 at he
    nlinarith [norm_nonneg (Q.2.2-Q.1)]
  rw [equal_arms M h]
  have hh : 0 < d23 Q := pow_pos hd _
  have hw := mul_pos (mul_pos (mul_pos M.grav
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.symm))) hh) (force_order hr hd hb)
  unfold base d23 d12 at *
  linarith only [hw]

def shift (Q : Bodies E) (u : ℝ) := (Q.1-u • rightGap Q,Q.2.1,Q.2.2)

lemma gap_inner (Q : Bodies E) :
    gap Q = -2*⟪leftGap Q,rightGap Q⟫-d23 Q := by
  unfold gap d12 d13 d23
  rw [← gap_sum,norm_add_sq_real]
  unfold leftGap rightGap
  ring

lemma gap_shift (Q : Bodies E) (u : ℝ) :
    gap (shift Q u) = gap Q - 2*u*d23 Q := by
  have h : leftGap (shift Q u) = leftGap Q + u • rightGap Q := by
    unfold leftGap shift; dsimp; abel
  rw [gap_inner,gap_inner,h,show rightGap (shift Q u) = rightGap Q from rfl,
    show d23 (shift Q u) = d23 Q from rfl,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold rightGap d23
  ring

lemma shift_tendsto (Q : Bodies E) (s : ℝ) :
    Tendsto (fun u => shift Q (s*u)) (𝓝[>] 0) (𝓝 Q) := by
  have hc : Continuous (fun u : ℝ => shift Q (s*u)) := by
    unfold shift
    fun_prop
  simpa [shift] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

end ThreeBody.Release
