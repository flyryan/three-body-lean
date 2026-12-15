module

public import ThreeBody.SpatialAverageGeometry
public import ThreeBody.SpaceFlyoutShootEnergy

/-! # The sharp coefficient for the selected non-symmetric launches -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Shooting.Tilt (Chosen initial mass)
variable {p v : ℝ}

lemma tilted (g : Shooting.Tilt.Oblique v f W d) (hv : 1 ≤ v) : Oblique W d := by
  have hh := g.along
  rw [real_inner_comm] at hh
  refine ⟨ne_of_gt (by linarith only [hv,hh]),?_⟩
  intro he
  have h := g.across
  rw [he] at h
  have hb : (0:E) 2 = 0 := rfl
  linarith only [hv,h,hb]

/-- A single tuple gives the limiting speed, timing law, nonzero signed
coefficient and sharp distance constant for every successful choice. -/
structure Match (v : ℝ) (f : ℝ → Triple3) (e l θ : ℝ) (W d : E) : Prop where
  root : 0 < l
  tilt : Shooting.Tilt.Oblique v f W d
  energy : l^2 = 4/3 * ‖W‖^2 - 4*e
  orbit : RadialPhase.Close (fun t => pair (f t)) (fun t => RadialPhase.radial 2 l θ t • d)
  phases : ∃ phase T C, RadialPhase.Schedule f (2/l^2) (l^3/2) θ phase T C
  law : Sharp mass f (2/l^2) W d
  positive : 0 < depth mass (2/l^2) W d

lemma match_exists (g : Chosen v k D f) :
    ∃ l θ W d, Match v f (mass.energyOf initial (Shooting.Tilt.velocity v k)) l θ W d := by
  have j := Ejection.journey g.run
  obtain ⟨l,θ,W,d,p,T,C,hl,hw,hd,hW,hc,hi,_,hx,hp⟩ :=
    RadialPhase.spatial j g.outcome g.no_floor
  have ho := g.directions hd hw hW (hi.limit (by decide))
  have hs := sharp j g.outcome g.limit hw hW hl hx
  rw [show gm mass = 2 by norm_num [gm,mass]] at hs hx hp
  have hf : 0 < 2/l^2 := by positivity
  have hh := (depth_pos mass hf hw).mpr (tilted ho g.fast)
  refine ⟨l,θ,W,d,hl,ho,?_,hx,⟨p,T,C,hp⟩,hs,hh⟩
  rw [Shooting.Tilt.weight,show Flyout.innerMass mass = 1/2 by
    norm_num [Flyout.innerMass,mass]] at hc
  linarith only [hc]

end Tidal.Average

end ThreeBody.Space
