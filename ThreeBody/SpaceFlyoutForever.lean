module

public import ThreeBody.SpaceFlyoutContinue

/-! # A single observation sufficient for permanent escape in the spatial three-body problem. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}
lemma Launch.unbounded (h : Launch M L v j e f D T) (H : MaximalFlight M Q V D f) :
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
    (hz.eventually (gt_mem_nhds (floor_pos M h.departure.test.spin)))).exists
  obtain ⟨v,hv,hsv⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨T,h.time⟩) hs.2
  have hm := H.flight.interval.Icc_subset h.time hv (show s ∈ Icc T v from ⟨hs.1.le,hsv.le⟩)
  exact hx.not_ge (h.continue hm hs.1.le).inside.1.le

theorem Launch.forever (h : Launch M L v j e f D T) (H : MaximalFlight M Q V D f) :
    Ici T ⊆ D := by
  intro t ht
  obtain ⟨s,hs,hst⟩ := not_bddAbove_iff.mp (h.unbounded H) t
  exact H.flight.interval.Icc_subset h.time hs ⟨ht,hst.le⟩

lemma Reach.advance (h : Reach M L v j e f T t) :
    ‖offset M (f T)‖ + v*(t-T) ≤ ‖offset M (f t)‖ := by
  have hi := increase (p₀ := fun s => ‖offset M (f s)‖ - v*s)
    h.time fun s hs => ⟨_,(radius_deriv (h.region s hs).toRoom (h.velocity s hs)).sub
      ((hasDerivAt_id' s).const_mul v),by linarith only [(h.restrict hs).rapid]⟩
  linarith only [hi]

/-- Conclusions in ordinary coordinates and physical time. The lower bound
on the binary separation and the speed bound are both strict. -/
structure Escape (M : Masses) (L v j : ℝ) (f : ℝ → Triple3) (D : Set ℝ) (T : ℝ) : Prop where
  domain : Ici T ⊆ D
  separation : ∀ t ≥ T, Newton.Apart (f t) (min (3*L) (floorRadius M j))
  binary : ∀ t ≥ T, floorRadius M j < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < L
  rotation : ∀ t ≥ T, j ≤ |Burrau.turn (f t) (deriv f t)|
  outward : ∀ t ≥ T, v < speed M (f t) (deriv f t)
  distance : ∀ t ≥ T, ‖offset M (f T)‖+v*(t-T) ≤ ‖offset M (f t)‖
  limit : Tendsto (fun t => ‖offset M (f t)‖) atTop atTop
  position : ∀ t ≥ T, HasDerivAt f (deriv f t) t
  force : ∀ t ≥ T, HasDerivAt (deriv f) (M.accel (f t)) t

theorem Launch.escape (h : Launch M L v j e f D T) (H : MaximalFlight M Q V D f) :
    Escape M L v j f D T := by
  have hh (t : ℝ) (ht : T ≤ t) := h.continue (h.forever H ht) ht
  refine ⟨h.forever H,fun t ht => ((hh t ht).region t (right_mem_Icc.mpr ht)).apart,
    fun t ht => (hh t ht).inside,fun t ht => (hh t ht).rotation,
    fun t ht => (hh t ht).rapid,fun t ht => (hh t ht).advance,?_,
    fun t ht => (hh t ht).velocity t (right_mem_Icc.mpr ht),
    fun t ht => (hh t ht).accel t (right_mem_Icc.mpr ht)⟩
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (b/v+T)] with t ht hbt
  have hm : b ≤ (t-T)*v := (div_le_iff₀ h.departure.test.pace).mp (by linarith only [hbt])
  linarith only [(hh t ht).advance,hm,norm_nonneg (offset M (f T))]

/-- The same test can be used directly on starting data. -/
theorem Ready.escape (h : Ready M L v j e Q V) (he : M.energyOf Q V ≤ e)
    (H : MaximalFlight M Q V D f) : Escape M L v j f D 0 := by
  have hi : Sundman.ordinary Q := ((h.region he).apart).ordinary h.test.margin
  apply Launch.escape (L:=L) (v:=v) (j:=j) (e:=e) _ H
  exact ⟨⟨_,he,H.flight⟩,H.flight.origin,H.position.symm ▸ hi,
    by rw [H.position,H.velocity.deriv]; exact h⟩

theorem Ready.exists (h : Ready M L v j e Q V) (he : M.energyOf Q V ≤ e) :
    ∃ D f, MaximalFlight M Q V D f ∧ Escape M L v j f D 0 := by
  obtain ⟨D,f,H⟩ := spatial M Q V (((h.region he).apart).ordinary h.test.margin)
  exact ⟨D,f,H,h.escape he H⟩

end Flyout

end ThreeBody.Space
