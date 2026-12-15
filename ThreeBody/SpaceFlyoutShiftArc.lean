module

public import ThreeBody.SpaceFlyoutWaveRun
public import ThreeBody.SpatialTuneResults

/-! # The ordinary part of the small transverse launch interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
open Tilt Tilt.Kick RadialPhase
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)

/-- We first prove the estimate on this dense set. The extension to all
parameters will take place in parameter space. -/
structure Arc (p k : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop extends Trial p k D f where
  narrow : |k| ≤ 1/100000
  positive : ∀ {t : ℝ}, 0 ≤ t → 0 < lengthAt f t

namespace Arc
variable (g : Arc p k D f)
include g

lemma future (ht : 0 ≤ t) : t ∈ D := g.tail.future ht

lemma far (ht : 0 ≤ t) : 0 < ‖jacobi mass f t‖ :=
  g.tail.pos.trans (sub_pos.mp (g.tail.positive ht))

theorem never (ht : 0 ≤ t) : Sundman.ordinary (f t) :=
  Ejection.outside_regular (g.tail.apart ht) (g.positive ht)

lemma newton (ht : 0 ≤ t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (mass.accel (f t)) t :=
  ⟨((g.physical ht).regular (g.never ht)).2.1.hasDerivAt,
    ((g.physical ht).regular (g.never ht)).2.2⟩

lemma room (ht : 0 ≤ t) : 498 + pace p * t ≤ clearance mass 2 f t := by
  have h := g.tail.grows t ht
  rw [clearance]
  rw [initial_radius g.run] at h
  linarith only [h]

lemma outskirts (ht : 0 ≤ t) :
    HasDerivAt (jacobi mass f) (deriv (jacobi mass f) t) t :=
  (Flyout.offset_deriv mass (g.newton ht).1).differentiableAt.hasDerivAt

lemma out_rate (ht : 0 ≤ t) :
    HasDerivAt (rho mass f) (radialSpeed mass f t) t :=
  BoundedPair.outer_rate (g.physical ht) (g.tail.apart ht) (g.far ht)

lemma out_lower (ht : 0 ≤ t) : 99/100*p ≤ radialSpeed mass f t :=
  (fast_pace g.fast).trans (g.tail.speed t ht).le

lemma cubic {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {m : ℝ → X}
    (ha : 0 < a) (H : ∀ t ≥ 0, ∃ w, HasDerivAt m w t ∧ ‖w‖ ≤ a / clearance mass 2 f t ^ 3)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖m t - m s‖ ≤ a/(491000*p) := by
  have hp := zero_lt_one.trans_le g.fast
  let b := 99/50*p
  let W := fun z => a/(b*clearance mass 2 f z^2)
  have hb : 0 < b := by unfold b;positivity
  have h : ‖m t - m s‖ ≤ W s - W t := by
    apply displacement ht
    intro u hu
    have hx := hs.trans hu.1
    have hy := g.tail.positive hx
    have Hc := g.tail.clear_rate g.run.flight hx
    obtain ⟨w,hw,he⟩ := H u hx
    refine ⟨w,-(2*a*radialSpeed mass f u/(b*clearance mass 2 f u^3)),hw,?_,?_⟩
    · convert! (hasDerivAt_const u a).div ((Hc.pow 2).const_mul b) (by dsimp; positivity) using 1
      dsimp
      field_simp
      ring
    rw [neg_neg]
    refine he.trans ?_
    field_simp
    unfold b
    linarith only [g.out_lower hx]
  apply h.trans ((sub_le_self _ (show 0 ≤ W t by
    have := g.tail.positive (hs.trans ht);unfold W;positivity)).trans _)
  apply div_le_div_of_nonneg_left ha.le (by positivity)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 498) (g.clear hs) 2
  unfold b
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,hp]

end Arc

end Tidal.Shooting.Shift

end ThreeBody.Space
