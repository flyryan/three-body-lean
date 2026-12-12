module

public import ThreeBody.Comparison
public import Mathlib.Topology.Order.ExtendFrom

/-!
# The virial extends to both ends

First work on a shorter interval ending at a regular time. The initial
virial limit vanishes by the chord estimate and the derivative of inertia.
The Riccati bound on such prefixes then bounds the virial all the way to a
possibly binary endpoint. No terminal regularization theorem is needed.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Path E} {T : ℝ}

lemma Unaligned.restrict (U : Unaligned P T) {b : ℝ} (hb : b ≤ T) : Unaligned P b :=
  fun t ht => U t ⟨ht.1,ht.2.trans_le hb⟩

namespace Motion
variable (H : Motion D T P)
include H

lemma restrict {b : ℝ} (h : 0 < b) (hb : b ≤ T) : Motion D b P := by
  have hs := Icc_subset_Icc_right (b := (0:ℝ)) hb
  have hi (t : ℝ) (ht : t ∈ Ioo 0 b) : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans_le hb⟩
  exact ⟨h,H.x0,H.y0,H.xc.mono hs,H.yc.mono hs,fun t ht => H.reg t (hi t ht),
    fun t ht => H.dx t (hi t ht), fun t ht => H.dy t (hi t ht),
    fun t ht => H.dv t (hi t ht), fun t ht => H.dw t (hi t ht),
    fun t ht => H.zero t (hi t ht)⟩

lemma radial_cont : ContinuousOn P.radial (Ioo 0 T) :=
  fun _ ht => (H.radial_deriv ht).continuousAt.continuousWithinAt

lemma chord_open {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a < b) :
    ‖P.x b-P.x a‖^2 + ‖P.y b-P.y a‖^2 ≤ 2*(b-a)*(P.radial b - P.radial a) := by
  have ht : Icc a b ⊆ Ioo 0 T := fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hs : Icc a b ⊆ Icc 0 T := ht.trans Ioo_subset_Icc_self
  have hi (t : ℝ) (hx : t ∈ Ioo a b) := ht (Ioo_subset_Icc_self hx)
  apply chord_estimate hab (H.xc.mono hs) (H.yc.mono hs) (H.radial_cont.mono ht)
    (fun t hx => H.dx t (hi t hx)) (fun t hx => H.dy t (hi t hx))
  intro t hx
  change HasDerivAt P.radial (P.energy2 t / 2) t
  rw [H.zero t (hi t hx),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact H.radial_deriv (hi t hx)

lemma early_limit {l : ℝ} (hl : Tendsto P.radial (𝓝[>] (0:ℝ)) (𝓝 l))
    {b : ℝ} (hb : b ∈ Ioo 0 T) : P.I b ≤ 2*b*(P.radial b - l) := by
  have hc {f : ℝ → E} (h : ContinuousOn f (Icc 0 T)) :
      Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
    (h 0 (left_mem_Icc.mpr H.time.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT H.time) Ioo_subset_Icc_self))
  have hlim := (((hc H.xc).const_sub (P.x b)).norm.pow 2).add
    (((hc H.yc).const_sub (P.y b)).norm.pow 2)
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim' := ((hi.const_sub b).const_mul 2).mul (hl.const_sub (P.radial b))
  have h := le_of_tendsto_of_tendsto hlim hlim' (by
    filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
    exact H.chord_open ha.1 hb.2 ha.2)
  simpa only [Path.I,H.x0,H.y0,sub_zero] using h

variable [Nonempty ι]

lemma initial_limit : Tendsto P.radial (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hne := nonempty_Ioo.mpr H.time
  have hb : BddBelow (P.radial '' Ioo 0 T) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (H.radial_pos ht).le
  let l := sInf (P.radial '' Ioo 0 T)
  have hl : Tendsto P.radial (𝓝[>] (0:ℝ)) (𝓝 l) :=
    H.radial_mono.monotoneOn.tendsto_nhdsWithin_Ioo_right hne hb
  have hn : 0 ≤ l := by
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsGT H.time] with t ht
    exact (H.radial_pos ht).le
  have hu : 2*l ≤ l := by
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsGT H.time] with t ht
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope P.I (fun x => 2 * P.radial x) ht.1
      (H.inertia_cont.mono (Icc_subset_Icc_right ht.2.le))
      (fun _ h => H.inertia_deriv ⟨h.1,h.2.trans ht.2⟩)
    rw [H.inertia_zero,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at he
    have hd : l ≤ P.radial c := csInf_le hb ⟨c,⟨hc.1,hc.2.trans ht.2⟩,rfl⟩
    apply le_of_mul_le_mul_left _ ht.1
    linarith only [he,mul_le_mul_of_nonneg_left hd ht.1.le,H.early_limit hl ht]
  have he : l = 0 := by linarith
  rwa [he] at hl

lemma extend {d : ℝ} (hd : Tendsto P.radial (𝓝[<] T) (𝓝 d)) :
    ∃ J, Virial T P J := by
  have hc := continuousOn_Icc_extendFrom_Ioo H.radial_cont H.initial_limit hd
  have he := extendFrom_extends H.radial_cont
  refine ⟨_,hc,he,?_⟩
  apply tendsto_nhds_unique (cont_right H.time hc)
  apply H.initial_limit.congr'
  filter_upwards [Ioo_mem_nhdsGT H.time] with t ht
  exact (he t ht).symm

lemma on_prefix {s : ℝ} (hs : s ∈ Ioo 0 T) : ∃ J, Virial s P J :=
  (H.restrict hs.1 hs.2.le).extend
    (H.radial_deriv hs).continuousAt.continuousWithinAt.tendsto

lemma radial_bound (U : Unaligned P T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    P.radial t ≤ P.I t / t := by
  obtain ⟨b,hbt,hb⟩ := exists_between ht.2
  obtain ⟨J,hJ⟩ := H.on_prefix ⟨ht.1.trans hbt,hb⟩
  have h := H.restrict (ht.1.trans hbt) hb.le
  have ht' : t ∈ Ioo 0 b := ⟨ht.1,hbt⟩
  rw [← hJ.interior t ht',← h.value_self hJ (U.restrict hb.le) ht']
  exact h.upper hJ (U.restrict hb.le) ht' _ _

lemma virial (U : Unaligned P T) : ∃ J, Virial T P J := by
  obtain ⟨c,hc,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr H.time.le) H.inertia_cont
  obtain ⟨s,hs,hs'⟩ := exists_between H.time
  have hb : BddAbove (P.radial '' Ioo 0 T) := by
    refine ⟨max (P.radial s) (P.I c / s),?_⟩
    rintro _ ⟨t,ht,rfl⟩
    rcases le_total t s with h|h
    · exact le_max_of_le_left (H.radial_mono.monotoneOn ht ⟨hs,hs'⟩ h)
    · refine le_max_of_le_right ((H.radial_bound U ht).trans ?_)
      rw [div_le_div_iff₀ ht.1 hs]
      have hi : P.I t ≤ P.I c := hmax (Ioo_subset_Icc_self ht)
      exact mul_le_mul hi h hs.le ((H.I_pos ht).le.trans hi)
  exact H.extend (H.radial_mono.monotoneOn.tendsto_nhdsWithin_Ioo_left
    (nonempty_Ioo.mpr H.time) hb)

end Motion
end ThreeBody
