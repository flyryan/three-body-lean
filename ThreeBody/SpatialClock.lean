module

public import ThreeBody.SpatialRun

/-! # The physical clock is strictly increasing even through an exact collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def clock (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, tick M e (z u)

def inverse (M : Masses) (e : ℝ) (z : ℝ → Phase) := Function.invFun (clock M e z)

def lifetime (M : Masses) (e : ℝ) (z : ℝ → Phase) := range (clock M e z)

lemma clock_zero (M : Masses) (e : ℝ) (z : ℝ → Phase) : clock M e z 0 = 0 := by
  simp [clock]

lemma strict_clock {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hn : ∀ t, 0 ≤ g t) (hp : ∀ t, ∀ᶠ s in 𝓝[≠] t, 0 < g s) : StrictMono f := by
  have hm := monotone_of_deriv_nonneg (f := f) (fun t => (hd t).differentiableAt)
    (fun t => by rw [(hd t).deriv]; exact hn t)
  intro a b hab
  refine (hm hab.le).lt_of_ne ?_
  intro he
  have hs := (hp a).filter_mono (nhdsGT_le_nhdsNE a)
  obtain ⟨t,ht,hg⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_lt_nhds hab |>.filter_mono nhdsWithin_le_nhds)).and hs).exists
  have hh : (fun _ : ℝ => f a) =ᶠ[𝓝 t] f := by
    filter_upwards [Icc_mem_nhds (show a < t from ht.1) ht.2] with u hu
    exact (hm.eq_of_ge_of_le he hu.1 hu.2).symm
  exact hg.ne ((hasDerivAt_const t (f a)).unique ((hd t).congr_of_eventuallyEq hh))

namespace Run
variable (H : Run M e z)
include H

lemma tick_cont : Continuous (fun s => tick M e (z s)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (tick_smooth M e (H.full t).1).continuousAt.comp (H.full.cont.continuousAt)

lemma clock_deriv (t : ℝ) : HasDerivAt (clock M e z) (tick M e (z t)) t :=
  intervalIntegral.integral_hasDerivAt_right (H.tick_cont.intervalIntegrable _ _)
    (H.tick_cont.stronglyMeasurableAtFilter _ _) H.tick_cont.continuousAt

lemma clock_cont : Continuous (clock M e z) :=
  continuous_iff_continuousAt.mpr fun t => (H.clock_deriv t).continuousAt

theorem increasing : StrictMono (clock M e z) := by
  apply strict_clock H.clock_deriv (fun _ => tick_nn _ _ _)
  intro t
  exact (H.clear t).mono fun _ hv => (tick_pos _ _ _).mpr hv

lemma back (t : ℝ) : inverse M e z (clock M e z t) = t :=
  Function.leftInverse_invFun H.increasing.injective _

lemma forth (ht : t ∈ lifetime M e z) : clock M e z (inverse M e z t) = t := by
  obtain ⟨s,rfl⟩ := ht
  rw [H.back s]

lemma inverse_zero : inverse M e z 0 = 0 := by
  simpa only [clock_zero] using H.back 0

lemma live_open : IsOpen (lifetime M e z) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,rfl⟩
  have h := Icc_mem_nhds (H.increasing (sub_one_lt t)) (H.increasing (lt_add_one t))
  exact mem_of_superset h (fun _ hu => intermediate_value_univ _ _ H.clock_cont hu)

lemma around (ht : t ∈ lifetime M e z) :
    clock M e z ∘ inverse M e z =ᶠ[𝓝 t] id :=
  eventually_of_mem (H.live_open.mem_nhds ht) fun _ hu => H.forth hu

lemma live_interval : (lifetime M e z).OrdConnected := by
  have h := (isPreconnected_univ.image (clock M e z) H.clock_cont.continuousOn).ordConnected
  rwa [image_univ] at h

lemma inverse_cont (ht : t ∈ lifetime M e z) : ContinuousAt (inverse M e z) t := by
  apply (H.increasing.isEmbedding_of_ordConnected H.live_interval).tendsto_nhds_iff.mpr
  rw [H.forth ht]
  exact tendsto_id.congr' (H.around ht).symm

lemma inverse_deriv (ht : t ∈ lifetime M e z) (hc : Clear z (inverse M e z t)) :
    HasDerivAt (inverse M e z) (tick M e (z (inverse M e z t)))⁻¹ t :=
  HasDerivAt.of_local_left_inverse (H.inverse_cont ht) (H.clock_deriv _)
    ((tick_pos _ _ _).mpr hc).ne' (H.around ht)

end Run

end ThreeBody.Space
