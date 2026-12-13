module

public import ThreeBody.PhysicalClock

/-! # Exact collapse time for every negative-energy direct equilateral launch -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace ThreeBody
open Sundman
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι} {P : Path E} {T t : ℝ} {C : Arc}

namespace Flight
variable (H : Flight D T P) (B : BestShape D (P.x T) (P.y T))
variable (hc : C.k = D.V (P.x T) (P.y T) * √(P.I T)) (he : C.e = P.h D T)
include H B hc he

theorem radial_clock_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => C.reading (P.I s) (P.radial s) - s) 0 t := by
  obtain ⟨h₁,h₂⟩ := H.drift_locked B H.end_zero.le ht
  have h₃ : C.k = D.V (P.x t) (P.y t)*√(P.I t) :=
    hc.trans (le_antisymm (B.least _ _ (H.regular ht)) h₂)
  have hi := H.positive_size (Ioo_subset_Ioc_self ht)
  have hz := C.change_zero (w := P.radial t/√(P.I t))
    (L := D.V (P.x t) (P.y t)+2*P.h D T) (sqrt_pos.mpr hi)
    (by rw [div_pow,sq_sqrt hi.le,div_eq_iff hi.ne']
        rw [H.speed ht] at h₁
        unfold Arc.e at he
        linarith only [h₁,congrArg (fun z => z*P.I t) he])
    (by unfold Arc.e at he
        linarith only [h₃,congrArg (fun z => z*√(P.I t)) he])
  have hh := C.reading_deriv (D := P.radial) (s := 1)
    (L := D.V (P.x t) (P.y t)+2*P.h D T) hi
    (by rw [one_mul]; exact (H.flow _ ht).inertia)
    (by rw [one_mul]; exact H.radial_deriv ht)
  simpa only [hz,sub_zero,mul_one,sub_self] using! hh.sub (hasDerivAt_id' t)

theorem radial_clock_upper : T ≤ C.reading (P.I T) (P.radial T) := by
  let f (s : ℝ) := C.reading (P.I s) (P.radial s) - s
  have hf : ContinuousOn f (Ioc 0 T) :=
    (C.reading_cont (fun _ h => H.positive_size h) (H.inertia_cont.mono Ioc_subset_Icc_self)
      (H.radial_cont.mono Ioc_subset_Icc_self)).sub continuousOn_id
  have hl : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    (hf T (right_mem_Ioc.mpr H.time)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT H.time) Ioo_subset_Ioc_self))
  have hg (a : ℝ) (ha : a ∈ Ioo 0 T) : f a = f T := by
    apply tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[<] T))
    apply hl.congr'
    filter_upwards [Ioo_mem_nhdsLT H.time] with u hu
    exact const_open (fun _ ht => H.radial_clock_deriv B hc he ht) hu ha
  have h₁ := start_tendsto H.time H.radial_cont
  rw [H.radial_zero] at h₁
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₂ := (h₁.neg.div_const (C.l^2)).sub hi
  rw [neg_zero,zero_div,sub_zero] at h₂
  apply sub_nonneg.mp
  change 0 ≤ f T
  apply le_of_tendsto h₂
  filter_upwards [Ioo_mem_nhdsGT H.time] with a ha
  rw [← hg a ha]
  change -(P.radial a)/C.l^2 - a ≤ _
  unfold f Arc.reading
  have hh := arctan_lt_pi_div_two (P.radial a/√(P.I a)/C.l)
  have hp := mul_nonneg (div_pos C.axis C.speed).le
    (show 0 ≤ π-2*arctan (P.radial a/√(P.I a)/C.l) by linarith only [hh])
  rw [neg_div]
  linarith only [hp]

end Flight

variable {M : Masses} {Q V : Bodies E} {b : E}

/-- Closed expression using only the starting data. -/
theorem Collapse.equilateral_time (H : Collapse M Q b T V) (hq : triangle Q)
    (heq : Uniform.equilateral Q) (hc : C.k = kappa M) (he : C.e = M.energyOf Q V) :
    T = C.reading (M.spread Q) (M.inward Q V) := by
  refine le_antisymm ?_ (H.velocity_deadline hc he.le)
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨P,G,hx,hy,hv⟩ := H.project h
  have hB := Sundman.best h hq heq
  rw [← hx,← hy] at hB
  rw [at_equilateral M (ordinary_triangle M hq) heq,M.binding_eq h,M.spread_eq h,
    ← hx,← hy] at hc
  rw [M.energy_eq h,hv,(launch_values (D := F.frame) hx hy).1] at he
  rw [M.spread_eq h,M.inward_eq h,hv,(launch_values (D := F.frame) hx hy).2,← hx,← hy]
  exact G.radial_clock_upper hB hc he

end ThreeBody
