module

public import ThreeBody.SpatialBurrauContinue

/-! # Permanent escape and ordinary motion for all later times -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

lemma Launch.unbounded (h : Launch f D T) (H : MaximalFlight masses Q V D f) :
    ¬ BddAbove D := by
  intro hb
  obtain ⟨u,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (eventually_mem_set.mpr (H.flight.isOpen.mem_nhds h.time) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi T)))).exists
  have hh : T < sSup D := lt_of_lt_of_le h₁ (le_csSup hb h₂)
  have hz : Tendsto (fun u => ‖pair (f u)‖) (𝓝[<] (sSup D)) (𝓝 0) := by
    simpa only [Function.comp_def,pair,diag,sub_self,norm_zero] using
      ((pair_cont.norm.tendsto _).comp (H.ends.1 hb))
  obtain ⟨s,hs,hx⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hh)).and
    (hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/648)))).exists
  obtain ⟨v,hv,hsv⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨T,h.time⟩) hs.2
  have hm := H.flight.interval.Icc_subset h.time hv (show s ∈ Icc T v from ⟨hs.1.le,hsv.le⟩)
  exact hx.not_ge (h.continue hm hs.1.le).inside.1.le

theorem Launch.forever (h : Launch f D T) (H : MaximalFlight masses Q V D f) :
    Ici T ⊆ D := by
  intro t ht
  obtain ⟨s,hs,hst⟩ := not_bddAbove_iff.mp (h.unbounded H) t
  exact H.flight.interval.Icc_subset h.time hs ⟨ht,hst.le⟩

/-- Information valid at every future time. This includes the full
ordinary domain and a single lower bound for all three separations. -/
structure Escape (f : ℝ → Triple3) (D : Set ℝ) (T : ℝ) : Prop where
  domain : Ici T ⊆ D
  separation : ∀ t ≥ T, Newton.Apart (f t) (1/648)
  binary : ∀ t ≥ T, ‖pair (f t)‖ < 2
  rotation : ∀ t ≥ T, 1/6 ≤ |turn (f t) (deriv f t)|
  distance : ∀ t ≥ T, 32+3/2*(t-T) ≤ ‖away (f t)‖
  limit : Tendsto (fun t => ‖away (f t)‖) atTop atTop

theorem Launch.escape (h : Launch f D T) (H : MaximalFlight masses Q V D f) :
    Escape f D T := by
  have hh (t : ℝ) (ht : T ≤ t) := h.continue (h.forever H ht) ht
  refine ⟨h.forever H,fun t ht => ((hh t ht).region t (right_mem_Icc.mpr ht)).apart
    (sub_nonneg.mpr ht),fun t ht => (hh t ht).inside.2,fun t ht => (hh t ht).rotation,
    fun t ht => (hh t ht).progress,?_⟩
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (b+T)] with t ht hbt
  linarith only [(hh t ht).progress,ht,hbt]

end Burrau

end ThreeBody.Space
