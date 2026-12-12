module

public import ThreeBody.Flight

/-! # Finite kinetic expenditure and zero angular momentum without an energy restriction -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}

namespace Flight
variable (H : Flight D T P)
include H

lemma open_chord {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a < b) :
    ‖P.x b-P.x a‖^2+‖P.y b-P.y a‖^2 ≤ 2*(b-a)*(P.spent D T b-P.spent D T a) := by
  have hi : Icc a b ⊆ Ioo 0 T := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hc := hi.trans Ioo_subset_Icc_self
  exact chord_estimate hab (H.xc.mono hc) (H.yc.mono hc)
    (fun _ h => (H.spent_deriv (hi h)).continuousAt.continuousWithinAt)
    (fun t h => (H.flow t (hi (Ioo_subset_Icc_self h))).dx)
    (fun t h => (H.flow t (hi (Ioo_subset_Icc_self h))).dy)
    (fun _ h => H.spent_deriv (hi (Ioo_subset_Icc_self h)))

lemma first_chord {l : ℝ} (hl : Tendsto (P.spent D T) (𝓝[>] (0:ℝ)) (𝓝 l))
    (ht : t ∈ Ioo 0 T) : P.I t ≤ 2*t*(P.spent D T t-l) := by
  have hf := (((start_tendsto H.time H.xc).const_sub (P.x t)).norm.pow 2).add
    (((start_tendsto H.time H.yc).const_sub (P.y t)).norm.pow 2)
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg := ((hi.const_sub t).const_mul 2).mul (hl.const_sub (P.spent D T t))
  have hh := le_of_tendsto_of_tendsto hf hg (by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
    exact H.open_chord ha.1 ht.2 ha.2)
  simpa only [Path.I,H.x0,H.y0,sub_zero] using hh

lemma spent_start : Tendsto (P.spent D T) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hb : BddBelow (P.spent D T '' Ioo 0 T) := by
    refine ⟨-(|P.h D T| * T)/2,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    apply le_trans _ (H.low ha)
    linarith only [mul_le_mul (le_abs_self (P.h D T)) ha.2.le ha.1.le (abs_nonneg _)]
  let l := sInf (P.spent D T '' Ioo 0 T)
  have hl : Tendsto (P.spent D T) (𝓝[>] (0:ℝ)) (𝓝 l) :=
    H.spent_mono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr H.time) hb
  have hn : 0 ≤ l := by
    have hh := ((hi.const_mul (P.h D T)).neg.div_const 2)
    simp only [mul_zero,neg_zero,zero_div] at hh
    apply le_of_tendsto_of_tendsto hh hl
    filter_upwards [Ioo_mem_nhdsGT H.time] with s hs
    exact H.low hs
  have hu : 2*l ≤ l := by
    have hv := hl.sub ((hi.const_mul (P.h D T)).div_const 2)
    rw [mul_zero,zero_div,sub_zero] at hv
    apply ge_of_tendsto hv
    filter_upwards [Ioo_mem_nhdsGT H.time] with s hs
    obtain ⟨c,hc,he⟩ := H.inertia_slope hs
    have hd : l ≤ P.spent D T c := csInf_le hb ⟨c,⟨hc.1,hc.2.trans hs.2⟩,rfl⟩
    apply le_of_mul_le_mul_left _ hs.1
    simp only [id_eq]
    linarith only [he,mul_le_mul_of_nonneg_left hd hs.1.le,H.first_chord hl hs]
  rwa [show l = 0 by linarith only [hn,hu]] at hl

lemma spent_zero : P.spent D T 0 = 0 := by simp [Path.spent,Path.radial,H.x0,H.y0]

lemma spent_cont : ContinuousOn (P.spent D T) (Icc 0 T) := by
  have hd : ContinuousOn (P.spent D T) (Ioo 0 T) :=
    fun _ hs => (H.spent_deriv hs).continuousAt.continuousWithinAt
  have hc := continuousOn_Icc_extendFrom_Ioo hd H.spent_start H.spent_left
  have he := extendFrom_extends hd
  apply hc.congr
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    rw [H.spent_zero]
    apply tendsto_nhds_unique H.spent_start
    apply (start_tendsto H.time hc).congr'
    filter_upwards [Ioo_mem_nhdsGT H.time] with s hs
    exact he s hs
  rcases ht.2.eq_or_lt with g|g
  · subst t
    apply tendsto_nhds_unique H.spent_left
    apply (end_tendsto H.time hc).congr'
    filter_upwards [Ioo_mem_nhdsLT H.time] with s hs
    exact he s hs
  exact (he _ ⟨h,g⟩).symm

lemma monotone : MonotoneOn (P.spent D T) (Icc 0 T) :=
  mono_closed H.spent_cont (fun _ ht => H.spent_deriv ht)
    (fun _ _ => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))

lemma spent_nonneg (ht : t ∈ Icc 0 T) : 0 ≤ P.spent D T t := by
  rw [← H.spent_zero]
  exact H.monotone (left_mem_Icc.mpr H.time.le) ht ht.1

lemma chord {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) :
    ‖P.x b-P.x a‖^2+‖P.y b-P.y a‖^2 ≤ 2*(b-a)*(P.spent D T b-P.spent D T a) := by
  have hc := Icc_subset_Icc ha hb
  have h (t : ℝ) (ht : t ∈ Ioo a b) : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
  exact chord_estimate hab (H.xc.mono hc) (H.yc.mono hc) (H.spent_cont.mono hc)
    (fun _ ht => (H.flow _ (h _ ht)).dx) (fun _ ht => (H.flow _ (h _ ht)).dy)
    (fun _ ht => H.spent_deriv (h _ ht))

lemma initial_chord (ht : t ∈ Ioc 0 T) : P.I t ≤ 2*t*P.spent D T t := by
  simpa only [Path.I,H.x0,H.y0,H.spent_zero,sub_zero] using H.chord le_rfl ht.2 ht.1

lemma speed_sample (ht : t ∈ Ioo 0 T) :
    ∃ a ∈ Ioo 0 t, t*P.energy2 a = 2*P.spent D T t := by
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope (P.spent D T) (fun x => P.energy2 x/2) ht.1
    (H.spent_cont.mono (Icc_subset_Icc_right ht.2.le))
    (fun _ h => H.spent_deriv ⟨h.1,h.2.trans ht.2⟩)
  rw [H.spent_zero,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at he
  exact ⟨a,ha,by linarith only [he]⟩

lemma still {s : ℝ} (hs : s ∈ Ioo 0 T) (u z : E) : spin P u z s = 0 := by
  let J := P.spent D T
  have hlim : Tendsto (fun r => 8*J r*‖u‖*‖z‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      ((H.spent_start.const_mul 8).mul_const ‖u‖).mul_const ‖z‖
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT H.time] with r hr
  obtain ⟨t,ht,hv⟩ := H.speed_sample hr
  have htT : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans hr.2⟩
  have hd (a : ℝ) (ha : a ∈ Ioo 0 T) : HasDerivAt (spin P u z) 0 a := by
    have h := H.flow a ha
    convert! ((((inner_fixed h.dx u).mul (inner_fixed h.dv z)).add
      ((inner_fixed h.dy u).mul (inner_fixed h.dw z))).sub
      ((inner_fixed h.dv u).mul (inner_fixed h.dx z))).sub
      ((inner_fixed h.dw u).mul (inner_fixed h.dy z)) using 1
    simp only [Form.X,Form.Y,inner_neg_left,inner_add_left,real_inner_smul_left]
    ring
  rw [const_open hd hs htT]
  have hJ : 0 ≤ J r := H.spent_nonneg (Ioo_subset_Icc_self hr)
  have hi := (H.initial_chord (Ioo_subset_Ioc_self htT)).trans (show 2*t*J t ≤ 2*r*J r from
    mul_le_mul (by linarith [ht.2]) (H.spent_mono htT hr ht.2.le)
      (H.spent_nonneg (Ioo_subset_Icc_self htT)) (by linarith [hr.1]))
  unfold Path.I at hi
  unfold Path.energy2 at hv
  have hxx : ‖P.x t‖^2 ≤ 2*r*J r := (le_add_of_nonneg_right (sq_nonneg _)).trans hi
  have hyy : ‖P.y t‖^2 ≤ 2*r*J r := (le_add_of_nonneg_left (sq_nonneg _)).trans hi
  have hvv : r*‖P.v t‖^2 ≤ 2*J r := by
    nlinarith only [hv,mul_nonneg hr.1.le (sq_nonneg ‖P.w t‖)]
  have hww : r*‖P.w t‖^2 ≤ 2*J r := by
    nlinarith only [hv,mul_nonneg hr.1.le (sq_nonneg ‖P.v t‖)]
  have h1 := short_product hr.1 hJ _ _ u z hxx hvv
  have h2 := short_product hr.1 hJ _ _ u z hyy hww
  have h3 := short_product hr.1 hJ _ _ z u hxx hvv
  have h4 := short_product hr.1 hJ _ _ z u hyy hww
  unfold spin
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp h3).2,(abs_le.mp h4).2]
  · linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h4).1]


lemma fan : Fan D 0 1 T P := ⟨one_pos,H.flow,fun _ h => H.rank _ (Ioo_subset_Ioc_self h),
  fun _ hs => H.still hs⟩

end Flight

end ThreeBody
