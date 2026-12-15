module

public import ThreeBody.SpatialTunePhase

/-! # Differentiating the normalized radius and radial momentum -/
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

def amplitudeAt (s : ℝ) := √(H.power s)
def cosine (s : ℝ) := H.line s/H.amplitudeAt s
def sine (s : ℝ) := H.radial s/H.amplitudeAt s

lemma amp_pos (hs : 0 ≤ s) : 0 < H.amplitudeAt s :=
  Real.sqrt_pos.mpr (H.positive hs)

lemma amp_squared (hs : 0 ≤ s) :
    H.amplitudeAt s ^ 2 = H.line s^2+H.radial s^2 := Real.sq_sqrt (H.positive hs).le

lemma amp_rate (hs : 0 ≤ s) :
    HasDerivAt H.amplitudeAt
      (H.radial s*(2*H.line s+H.force s)/H.amplitudeAt s) s := by
  have hp : HasDerivAt H.power (2*(H.radial s*(2*H.line s+H.force s))) s := by
    convert! ((H.line_rate hs).pow 2).add ((H.radial_rate hs).pow 2) using 1
    ring
  convert! hp.sqrt (H.positive hs).ne' using 1
  unfold amplitudeAt
  ring

lemma speed_eq (hs : 0 ≤ s) : H.speed s =
    2-H.line s*(2*H.line s+H.force s)/(H.amplitudeAt s)^2 := by
  rw [H.amp_squared hs]
  unfold speed power drive force line
  ring

lemma component_x (hs : 0 ≤ s) :
    HasDerivAt H.cosine (H.speed s*H.sine s) s := by
  convert! (H.line_rate hs).div (H.amp_rate hs) (H.amp_pos hs).ne' using 1
  rw [H.speed_eq hs,sine]
  have ha := H.amp_pos hs
  field_simp

lemma component_y (hs : 0 ≤ s) :
    HasDerivAt H.sine (-(H.speed s)*H.cosine s) s := by
  convert! (H.radial_rate hs).div (H.amp_rate hs) (H.amp_pos hs).ne' using 1
  rw [H.speed_eq hs,cosine]
  have ha := H.amp_pos hs
  field_simp
  ring_nf
  rw [H.amp_squared hs]
  ring

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
