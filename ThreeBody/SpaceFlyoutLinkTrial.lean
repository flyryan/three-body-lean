module

public import ThreeBody.SpaceFlyoutLinkEqual

/-! # A continuum of shots, including those with an exact binary impact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

/-- All shots in the two-parameter window. There is no hypothesis on
the limiting spin, nor on the absence of future collisions. -/
structure Trial (p k : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  run : MaximalFlight mass initial (Tilt.velocity p k) D f
  fast : 1 ≤ p
  small : |k| ≤ 1/100

lemma of_chosen (g : Tilt.Chosen p k D f) : Trial p k D f := ⟨g.run,g.fast,g.small.le⟩

namespace Trial
variable (g : Trial p k D f)
include g

lemma tail :
    Tail mass (mass.energyOf initial (Tilt.velocity p k)) 2 D f 0 (Tilt.pace p) :=
  Tilt.opens g.run g.fast (g.small.trans_lt (by norm_num))

def leg : Leg mass f := ⟨_,0,2,Tilt.pace p,D,g.run.flight,g.tail⟩

lemma exists_ray : ∃ α, Ray g.leg α := by
  obtain ⟨α,hα⟩ := change_exists g.run.flight (fun _ h => g.tail.future h)
    (show (0:ℝ)<2 by norm_num) (fun t ht => (g.tail.short t ht).le) (fun _ ht => g.tail.apart ht)
  exact ⟨α,hα,rfl,by rw [g.run.position]; exact Tilt.ordinary⟩

lemma physical (ht : 0 ≤ t) :
    Physical mass (mass.energyOf initial (Tilt.velocity p k)) f t :=
  g.run.flight.laws t (g.tail.future ht)

lemma clear (ht : 0 ≤ t) : 498 ≤ clearance mass 2 f t := by
  have hg := g.tail.grows t ht
  rw [Tilt.initial_radius g.run] at hg
  unfold clearance
  linarith only [hg,mul_nonneg g.tail.pace.le ht]

lemma separated (ht : 0 ≤ t) : 498 ≤ separation (f t) :=
  (g.clear ht).trans (BoundedPair.below mass (g.tail.short t ht).le)

lemma start_speed : deriv (jacobi mass f) 0 = p • axis :=
  (Flyout.offset_deriv mass g.run.velocity).deriv.trans (Tilt.velocity_offset _ _)

lemma course (ht : 0 ≤ t) : ‖deriv (jacobi mass f) t - p • axis‖ ≤ 1/(70*p) := by
  obtain ⟨W,_,_,hw⟩ := g.tail.velocity_limit g.run.flight
  have hp := zero_lt_one.trans_le g.fast
  have hv (s : ℝ) (hs : 0 ≤ s) : ‖W - deriv (jacobi mass f) s‖ ≤ 1/(140*p) := by
    apply (hw s hs).trans
    rw [Tilt.gravity,div_le_div_iff₀ (mul_pos g.tail.pace (g.tail.positive hs)) (by positivity)]
    linarith only [mul_le_mul (Tilt.pace_le g.fast) (g.clear hs) (by norm_num) g.tail.pace.le,hp]
  have hm := hv t ht
  rw [norm_sub_rev] at hm
  rw [←g.start_speed]
  exact (norm_sub_le_norm_sub_add_norm_sub _ W _).trans ((add_le_add hm (hv 0 le_rfl)).trans_eq
    (by ring))

end Trial

end Slow

end Shooting
end Tidal

end ThreeBody.Space
