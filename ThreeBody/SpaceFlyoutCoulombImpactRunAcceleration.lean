module

public import ThreeBody.SpaceFlyoutCoulombImpactRunAxis

/-! # A factorization of the Euler shape force for masses 32, 8, 1 -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
namespace Shuttle
open Ejection.Line (pt Inline)
open Horizon.PositiveTime (signedRate guard guard_safe)
variable {κ₀ σ₀ : ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ}
lemma pull_zero (ha : 0 < a) : pull (pt a) 0 = 1/a^2 := by
  rw [pull,Ejection.Line.pt_norm,abs_of_pos ha]
  simp only [PiLp.smul_apply,smul_eq_mul,Ejection.Line.pt_proj]
  field_simp

lemma accelerations (hi : Inline P) (hp : ok P) :
    (body.accel P).1 0 = 8/(ab P)^2+1/(ab P+bc P)^2 ∧
    (body.accel P).2.1 0 = 1/(bc P)^2-32/(ab P)^2 ∧
    (body.accel P).2.2 0 = -32/(ab P+bc P)^2-8/(bc P)^2 := by
  obtain ⟨hu,hv,hs⟩ := distances hi
  simp only [Masses.accel,hu,hv,hs,body,PiLp.add_apply,PiLp.sub_apply,PiLp.neg_apply,
    PiLp.smul_apply,smul_eq_mul,pull_zero hp.1,pull_zero hp.2,pull_zero (add_pos hp.1 hp.2)]
  constructor
  · ring
  constructor <;> ring

lemma span_accel (hi : Inline P) (hp : ok P) : lin 1 1 (body.accel P) ≤ 0 := by
  have h₀ : 0 ≤ 8/(ab P)^2+8/(bc P)^2+33/(ab P+bc P)^2 := by positivity
  obtain ⟨ha,_,hc⟩ := accelerations hi hp
  rw [lin,ab,bc,ha,hc]
  convert! neg_nonpos.mpr h₀ using 1
  ring

def boost (u v : ℝ) :=
  (19*u^3+76*u^2*v+130*u*v^2+52*v^3)/(u^2*v^2*(u+v)^2)

lemma boost_pos (ha : 0 < a) (hb : 0 < b) : 0 < boost a b := by
  rw [boost]
  positivity

lemma tilt_accel (s : ℝ) (hi : Inline P) (hp : ok P) :
    lin s (-2*s) (body.accel P) = boost (ab P) (bc P)*lin s (-2*s) P := by
  obtain ⟨ha,hb,hc⟩ := accelerations hi hp
  have h₁ := hp.1
  have h₂ := hp.2
  rw [lin,ab,bc,ha,hb,hc,lin,boost]
  field_simp
  ring

end Shuttle

end Impact

end Tidal.LongRange

end ThreeBody.Space
