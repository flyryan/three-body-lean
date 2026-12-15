module

public import ThreeBody.SpaceFlyoutCoulombRead

/-! # The constant after the logarithmic term along the physical minima -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
/-- The coefficient of 1/t following the logarithmic term of t^4 r. -/
def correction (M : Masses) (a : ℝ) (W B d : E) : ℝ :=
  ⟪driftSpin M a W B d,coefficient M a W d⟫/gm M

structure Expansion (M : Masses) (f : ℝ → Triple3) (a : ℝ) (W B d : E) : Prop where
  offset : Offset M f W B
  spin : Near M f W (coefficient M a W d) (driftSpin M a W B d)
  shifted : TightFloor f (excess M f W (depth M a W d)) (correction M a W B d)
  physical : TightFloor f (finitePart (shift M W) (depth M a W d) f) (correction M a W B d)

/-- Gives both the limit at every late local minimum and the liminf over
all times, in the physical variables with an arbitrary origin of time. -/
theorem periapsis (H : Ejection.Journey M e D f) (h : Outcome D f)
    (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) (hw : 0 < ‖W‖)
    (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W))
    (hl : 0 < ℓ) (hd : ‖d‖ = 1) (hx : RadialPhase.Close (fun t => pair (f t))
      (fun t => RadialPhase.radial (gm M) ℓ θ t • d)) :
    ∃! B, Expansion M f (gm M/ℓ^2) W B d := by
  obtain ⟨g,_⟩ := RadialPhase.make_clock H h hz
  obtain ⟨B,hB,hu⟩ := offset H.toFlight h (RadialPhase.repeat_line (gm_pos M) hl hx) hw hW
  have hn := near H.toFlight h hz hw hB hl hd hx
  have hp := hn.floor g
  exact ⟨B,⟨hB,hn,hp,hp.read⟩,fun B' h' => hu B' h'.offset⟩

theorem limiting_values (h : Expansion M f a W B d) :
    (minima f).NeBot ∧
    Tendsto (fun t => t*(t^4 * lengthAt f t-depth M a W d) +
      4*shift M W*depth M a W d*log t) (minima f) (𝓝 (correction M a W B d)) ∧
    liminf (fun t => t*(t^4 * lengthAt f t-depth M a W d) +
      4*shift M W*depth M a W d*log t) atTop = correction M a W B d :=
  ⟨h.physical.recurrent,h.physical.limit,h.physical.lower⟩

end Tidal.LongRange

end ThreeBody.Space
