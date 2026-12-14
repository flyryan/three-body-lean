module

public import ThreeBody.SpatialTidalContinue

/-! # Collision-free escape for arbitrary masses from one state of the system -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Bounds
variable {b : Bounds M}

lemma Check.unbounded (h : b.Check (f T) (deriv f T)) (hT : T ∈ D) (H : MaximalFlight M Q V D f) :
    ¬ BddAbove D := by
  intro hb
  obtain ⟨u,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (eventually_mem_set.mpr (H.flight.isOpen.mem_nhds hT) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi T)))).exists
  have hh : T < sSup D := lt_of_lt_of_le h₁ (le_csSup hb h₂)
  have hz : Tendsto (fun u => ‖pair (f u)‖) (𝓝[<] (sSup D)) (𝓝 0) := by
    simpa only [Function.comp_def,pair,diag,sub_self,norm_zero] using
      ((pair_cont.norm.tendsto _).comp (H.ends.1 hb))
  obtain ⟨s,hs,hx⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hh)).and
    (hz.eventually (gt_mem_nhds (b.lower)))).exists
  obtain ⟨v,hv,hsv⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨T,hT⟩) hs.2
  have hm := H.flight.interval.Icc_subset hT hv (show s ∈ Icc T v from ⟨hs.1.le,hsv.le⟩)
  exact hx.not_ge (h.extend H hT hm hs.1.le).inside.1.le

theorem Check.forever (h : b.Check (f T) (deriv f T)) (hT : T ∈ D) (H : MaximalFlight M Q V D f) :
    Ici T ⊆ D := by
  intro t ht
  obtain ⟨s,hs,hst⟩ := not_bddAbove_iff.mp (h.unbounded hT H) t
  exact H.flight.interval.Icc_subset hT hs ⟨ht,hst.le⟩

/-- Consequences for every future time. The speed refers to the distance
from A to the barycenter of B,C. The angular momentum is per unit reduced mass. -/
structure Future (b : Bounds M) (f : ℝ → Triple3) (D : Set ℝ) (T : ℝ) : Prop where
  domain : Ici T ⊆ D
  motion : ∀ t ≥ T, HasDerivAt f (deriv f t) t ∧
    HasDerivAt (deriv f) (M.accel (f t)) t
  pair_bounds : ∀ t ≥ T, b.minimum < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < b.L
  angular : ∀ t ≥ T, b.j + b.tail b.torque (f t) ≤ ‖spin (f t) (deriv f t)‖
  energy : ∀ t ≥ T, specific M (f t) (deriv f t) + b.tail b.work (f t) < -(gm M/b.L)
  speed_bound : ∀ t ≥ T, b.v < Flyout.speed M (f t) (deriv f t)
  distance : ∀ t ≥ T, ‖Flyout.offset M (f T)‖ + b.v*(t-T) ≤ ‖Flyout.offset M (f t)‖
  apart : ∀ t ≥ T, Newton.Apart (f t) (min (b.gap (f T)) b.minimum)
  left_limit : Tendsto (fun t => ‖(f t).2.1-(f t).1‖) atTop atTop
  right_limit : Tendsto (fun t => ‖(f t).2.2-(f t).1‖) atTop atTop

theorem Check.future (h : b.Check (f T) (deriv f T)) (hT : T ∈ D)
    (H : MaximalFlight M Q V D f) : b.Future f D T := by
  have ht (t : ℝ) (ha : T ≤ t) := h.extend H hT (h.forever hT H ha) ha
  have hz (t : ℝ) (ha : T ≤ t) := (ht t ha).zone t (right_mem_Icc.mpr ha)
  have hx : Tendsto (fun t => b.gap (f t)) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (a/b.v+T)] with t ha ht'
    have hm : a ≤ (t-T)*b.v := (div_le_iff₀ b.pace).mp (by linarith only [ht'])
    linarith only [(ht t ha).growth,hm,h.clear]
  refine ⟨h.forever hT H,fun t ha => ⟨(ht t ha).velocity _ (right_mem_Icc.mpr ha),
    (ht t ha).force _ (right_mem_Icc.mpr ha)⟩,fun t ha => (ht t ha).inside,
    fun t ha => (ht t ha).rotation,fun t ha => (ht t ha).working (fun u hu =>
      ((ht t ha).restrict hu).bound.le),fun t ha => (ht t ha).rapid,?_,?_,?_,?_⟩
  · intro t ha
    have he := (ht t ha).growth
    unfold gap at he
    linarith only [he]
  · intro t ha
    have hg := (le_add_of_nonneg_right (mul_nonneg b.pace.le
      (sub_nonneg.mpr ha))).trans (ht t ha).growth
    exact ⟨(min_le_left ..).trans (hg.trans (hz t ha).clear.1),
      (min_le_right ..).trans (hz t ha).big,(min_le_left ..).trans (hg.trans (hz t ha).clear.2)⟩
  · apply tendsto_atTop_mono' _ _ hx
    filter_upwards [eventually_ge_atTop T] with t ha
    exact (hz t ha).clear.1
  apply tendsto_atTop_mono' _ _ hx
  filter_upwards [eventually_ge_atTop T] with t ha
  exact (hz t ha).clear.2

theorem Check.exists (h : b.Check Q V) :
    ∃ D f, MaximalFlight M Q V D f ∧ b.Future f D 0 := by
  obtain ⟨D,f,H⟩ := spatial M Q V h.zone.ordinary
  have hh : b.Check (f 0) (deriv f 0) := by rwa [H.position,H.velocity.deriv]
  exact ⟨D,f,H,hh.future H.flight.origin H⟩

end Bounds

end Tidal

end ThreeBody.Space
