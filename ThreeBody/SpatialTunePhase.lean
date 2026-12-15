module

public import ThreeBody.SpatialTuneSpeed

/-! # A global increasing phase measured from release -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

lemma flux_cont (hs : 0 ≤ s) : ContinuousAt H.flux s := by
  have ht := H.ray.nonneg hs
  have hh := H.trial.physical ht
  exact ((pair_cont.continuousAt.comp hh.cont).inner
    (BoundedPair.field_continuous hh (H.trial.tail.apart ht))).comp
      (H.ray.rate s hs).continuousAt

lemma smooth (hs : 0 ≤ s) : ContinuousAt H.speed s := by
  have hc := (H.radius_rate hs).continuousAt
  have hd := (H.line_rate hs).continuousAt
  have hh : ContinuousAt H.heat s :=
    (H.trial.leg.instant_cont (H.ray.nonneg hs)).comp (H.ray.rate s hs).continuousAt
  have hp : ContinuousAt H.power s :=
    (hd.pow 2).add ((H.radial_rate hs).continuousAt.pow 2)
  have hu : ContinuousAt H.drive s :=
    (continuousAt_const.add (continuousAt_const.mul hh)).add (H.flux_cont hs)
  exact continuousAt_const.sub ((hd.mul (hu.mul hc)).div hp (H.positive hs).ne')

def angle (s : ℝ) := ∫ u in (0:ℝ)..s, H.speed (max 0 u)

lemma angle_zero : H.angle 0 = 0 := by simp [angle]

lemma angle_rate (hs : 0 ≤ s) : HasDerivAt H.angle (H.speed s) s := by
  have hc : Continuous (fun u => H.speed (max 0 u)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (H.smooth (le_max_left 0 u)).comp (continuousAt_const.max continuousAt_id)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) (hc.stronglyMeasurableAtFilter _ _) (hc.continuousAt (x:=s))
  rwa [max_eq_right hs] at hd

lemma travel (hs : 0 ≤ s) (ht : s ≤ t) :
    H.angle t - H.angle s ∈ Icc (8/5*(t-s)) (12/5*(t-s)) := by
  have ha := increase (p₀:=fun u => H.angle u - 8/5*u) ht (by
    intro u hu
    have hx := hs.trans hu.1
    exact ⟨_,(H.angle_rate hx).sub ((hasDerivAt_id' u).const_mul _),
      by linarith only [(H.speed_band hx).1]⟩)
  have hb := increase (p₀:=fun u => 12/5*u - H.angle u) ht (by
    intro u hu
    have hx := hs.trans hu.1
    exact ⟨_,((hasDerivAt_id' u).const_mul _).sub (H.angle_rate hx),
      by linarith only [(H.speed_band hx).2]⟩)
  constructor <;> linarith only [ha,hb]

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
