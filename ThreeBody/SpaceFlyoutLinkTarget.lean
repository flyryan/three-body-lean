module

public import ThreeBody.SpaceFlyoutLinkStart

/-! # The limiting signed spin as a function of both launch parameters -/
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

variable {z₁ z₂ : Point} {z₃ z₄ : ℝ → Point} {δ X : ℝ}

def flight (p k : ℝ) :=
  (ThreeBody.Space.spatial mass initial (Tilt.velocity p k) Tilt.ordinary).choose_spec.choose

def terminal (p k : ℝ) := atTop.limUnder (BoundedPair.turn (flight p k))
def target (p k : ℝ) := terminal p k 2

lemma actual (hp : 1 ≤ p) (hk : |k| ≤ 1/100) : ∃ D, Trial p k D (flight p k) :=
  ⟨_,(ThreeBody.Space.spatial mass initial (Tilt.velocity p k) Tilt.ordinary).choose_spec.choose_spec,
    hp,hk⟩

lemma component (x : E) : |x 2| ≤ ‖x‖ := PiLp.norm_apply_le x 2

namespace Trial
variable (g : Trial p k D f)
include g

lemma at_launch : signed f 0 = k := by
  rw [signed,BoundedPair.turn,g.run.position,g.run.velocity.deriv,Tilt.initial_turn]

lemma arrives : Tendsto (BoundedPair.turn f) atTop (𝓝 (terminal p k)) := by
  obtain ⟨x,hx,_⟩ := g.tail.spin_limit g.run.flight
  obtain ⟨D',h⟩ := actual g.fast g.small
  have he : BoundedPair.turn f =ᶠ[atTop] BoundedPair.turn (flight p k) := by
    have hu := (g.run.unique h.run).2
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hv : f =ᶠ[𝓝 t] flight p k :=
      eventually_of_mem (g.run.flight.isOpen.mem_nhds (g.tail.future ht)) fun _ hu' => hu hu'
    rw [BoundedPair.turn,BoundedPair.turn,hv.eq_of_nhds,hv.deriv_eq]
  rwa [terminal,(hx.congr' he).limUnder_eq]

lemma signed_limit : Tendsto (signed f) atTop (𝓝 (target p k)) :=
  ((proj_cont 2).tendsto _).comp g.arrives

lemma hit_iff : target p k = 0 ↔ Tendsto (BoundedPair.turn f) atTop (𝓝 0) := by
  constructor
  · intro h
    have hh := planar_limit g.run Tilt.flat (Tilt.flat_velocity _ _)
      (fun _ ht => g.tail.future ht) g.arrives h
    rw [←hh]
    exact g.arrives
  · intro h
    rw [target,tendsto_nhds_unique g.arrives h]
    rfl

lemma uncertainty (ht : 0 ≤ t) :
    |target p k - signed f t| ≤ 4/(Tilt.pace p * clearance mass 2 f t^2) := by
  obtain ⟨x,hx,hb⟩ := g.tail.spin_limit g.run.flight
  have h := hb t ht
  rw [tendsto_nhds_unique hx g.arrives,angularCost] at h
  exact (component (terminal p k - BoundedPair.turn f t)).trans
    (h.trans_eq (by norm_num [Tilt.mass];ring))

end Trial

end Slow

end Shooting
end Tidal

end ThreeBody.Space
