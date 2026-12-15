module

public import ThreeBody.SpatialAverageBounds

/-! # Collision-free escape with a sharp closest approach law at prescribed energy -/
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
open Shooting.Tilt (axis base axis_norm base_norm)
variable (g : Chosen v k D f) (m : Match v f (mass.energyOf initial (Shooting.Tilt.velocity v k)) l θ W d)

/-- A summary expressed in physical time for a fixed outer speed and
energy. The constants in the minimum law do not depend on the cycle. -/
structure Realization (v k e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (b : ℝ) : Prop where
  speed : 1 ≤ v
  tilt : -(1/50000) ≤ k ∧ k < 0
  energy : mass.energyOf initial (Shooting.Tilt.velocity v k) = e
  launch : MaximalFlight mass initial (Shooting.Tilt.velocity v k) D f
  motion : ∀ t ≥ 0, t ∈ D ∧ Sundman.ordinary (f t) ∧
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (mass.accel (f t)) t ∧
    500 + 9/10*v*t ≤ ‖jacobi mass f t‖ ∧ 0 < lengthAt f t ∧ lengthAt f t < 2 ∧
    Shooting.signed f t < 0
  vanishes : Tendsto (BoundedPair.turn f) atTop (𝓝 0)
  minimum : Tendsto (fun t => t^4 * lengthAt f t) (minima f) (𝓝 b)
  lower : liminf (fun t => t^4 * lengthAt f t) atTop = b
  recurrent : (minima f).NeBot
  positive : 0 < b
  scale : 1/25 ≤ v^6*b ∧ v^6*b ≤ 3/50
  formula : ∃ l θ W d, Match v f e l θ W d ∧ b = depth mass (2/l^2) W d

include g in
lemma realize : ∃ b, Realization v k (mass.energyOf initial (Shooting.Tilt.velocity v k)) D f b := by
  obtain ⟨l,θ,W,d,h⟩ := match_exists g
  exact ⟨_,g.fast,⟨g.lower,g.initial_sign⟩,rfl,g.run,
    fun t ht => ⟨g.future ht,g.never ht,(g.newton ht).1,(g.newton ht).2,
      g.growth ht,g.positive ht,g.tail.short t ht,g.negative ht⟩,g.limit,h.law.closest,
    h.law.lower,h.law.recurrent,h.positive,uniform_depth g h,l,θ,W,d,h,rfl⟩

theorem prescribed (he : -(2/3) ≤ e) :
    ∃ v k D f b, Realization v k e D f b := by
  obtain ⟨v,k,D,f,h,rfl⟩ := Shooting.Tilt.tuned he
  exact ⟨v,k,D,f,realize h⟩

theorem speed (hv : 1 ≤ v) :
    ∃ k D f e b, Realization v k e D f b := by
  obtain ⟨k,D,f,h⟩ := Shooting.Tilt.fixed_speed hv
  exact ⟨k,D,f,_,realize h⟩

/-- The outer speed is exactly one. The only undetermined input is k. -/
theorem unit :
    ∃ k D f e b, Realization 1 k e D f b ∧ e < -(2/3) ∧ 1/25 ≤ b ∧ b ≤ 3/50 := by
  obtain ⟨k,D,f,h,he⟩ := Shooting.Tilt.unit_speed
  obtain ⟨b,hb⟩ := realize h
  exact ⟨k,D,f,_,b,hb,he,by simpa only [one_pow,one_mul] using hb.scale⟩

end Tidal.Average

end ThreeBody.Space
