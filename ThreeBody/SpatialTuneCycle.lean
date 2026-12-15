module

public import ThreeBody.SpatialTuneSpin

/-! # The radial oscillator through ordinary and collision phases -/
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

def radius (s : ℝ) := lengthAt H.f (H.α s)
def radial (s : ℝ) := pairing H.f (H.α s)
def heat (s : ℝ) := instant mass H.trial.leg.e H.f (H.α s)
def flux (s : ℝ) := Detection.effect mass H.f (H.α s)
def spin (s : ℝ) := signed H.f (H.α s)
def line (s : ℝ) := 2*H.radius s-1
def force (s : ℝ) := 2+(2*H.heat s+H.flux s)*H.radius s
def power (s : ℝ) := H.line s^2+H.radial s^2

lemma start : H.line 0 = 1 ∧ H.radial 0 = 0 := by
  simp only [line,radius,radial,H.ray.start,lengthAt,Detection.innerRadius,pairing,H.trial.run.position,
    H.trial.run.velocity.deriv,Tilt.initial_pair,Tilt.base_norm,Tilt.velocity_pair]
  norm_num [real_inner_smul_right,base,normal,PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply]

lemma size (hs : 0 ≤ s) : H.radius s ∈ Icc (0:ℝ) (11/10) :=
  ⟨norm_nonneg _,H.trial.short (H.ray.nonneg hs)⟩

lemma radius_rate (hs : 0 ≤ s) : HasDerivAt H.radius (H.radial s) s :=
  H.ray.radial hs

lemma line_rate (hs : 0 ≤ s) : HasDerivAt H.line (2*H.radial s) s :=
  ((H.radius_rate hs).const_mul 2).sub_const 1

lemma radial_rate (hs : 0 ≤ s) : HasDerivAt H.radial (H.force s) s := by
  have h := H.ray.dilation hs
  rw [two] at h
  exact h

lemma energy (hs : 0 ≤ s) : H.heat s ∈ Icc (-(21/10)) (-(19/10)) :=
  H.trial.energy (H.ray.nonneg hs)

lemma influence (hs : 0 ≤ s) : |H.flux s| ≤ 1/100 :=
  H.trial.small_effect (H.ray.nonneg hs)

lemma norm_id (hs : 0 ≤ s) :
    H.power s = 1 + (4+2*H.heat s)*H.radius s^2 - H.spin s^2 := by
  have hh : H.spin s^2 + H.radial s^2 = 4*H.radius s + 2*H.heat s*H.radius s^2 :=
    H.trial.areas (H.ray.nonneg hs)
  rw [power,line]
  linarith only [hh]

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
