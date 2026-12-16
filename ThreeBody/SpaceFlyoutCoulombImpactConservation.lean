module

public import ThreeBody.SpaceFlyoutCoulombImpactSensor

/-! # The whole angular momentum at a contact, in either time direction -/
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
lemma spin_run (H : Run M e z) (s t : ℝ) (hs : s ≤ t) (x y : E) :
    angular (z t) x y = angular (z s) x y := by
  have ha := Horizon.angular_constant (H.shift s) (sub_nonneg.mpr hs) x y
  rwa [add_sub_cancel,add_zero] at ha

lemma spin_invariant (H : Flight M e D f) (hs : s ∈ D) (ht : t ∈ D)
    (ho : Sundman.ordinary (f s)) (hu : Sundman.ordinary (f t)) :
    total M (f t) (deriv f t) = total M (f s) (deriv f s) := by
  obtain ⟨z,hz⟩ := H.follows
  apply vector_eq
  intro x y
  rw [←angular_vector,←angular_vector,Drifting.angular_read hz ht hu,
    Drifting.angular_read hz hs ho]
  rcases le_total (ThreeBody.Space.inverse M e z s) (ThreeBody.Space.inverse M e z t) with h|h
  · exact spin_run hz.run _ _ h _ _
  exact (spin_run hz.run _ _ h _ _).symm

namespace Site
variable (j : Site M e D f τ)
include j


lemma pair_vanish : Tendsto (fun t => Tidal.spin (f t) (deriv f t)) (𝓝 τ) (𝓝 0) :=
  squeeze_zero_norm' (Eventually.of_forall fun _ => moment_le _ _) j.slow

lemma outside_spin : ContinuousAt (outerSpin M f) τ :=
  moment_limit (Ejection.spectator_diff j.law j.separate).continuousAt
    (Ejection.spectator_law j.flight j.here j.separate).continuousAt

lemma spin (hs : s ∈ D) (ho : Sundman.ordinary (f s)) :
    total M (f s) (deriv f s) = outerMass M • outerSpin M f τ := by
  have he := (j.pair_vanish.const_smul (innerMass M)).add
    (j.outside_spin.tendsto.const_smul (outerMass M))
  rw [smul_zero,zero_add] at he
  have h₀ := he.mono_left (nhdsWithin_le_nhds (s:={τ}ᶜ))
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds (x:=total M (f s) (deriv f s))) h₀
  filter_upwards [j.vicinity] with t ht
  rw [←spin_invariant j.flight hs ht.1 ho ht.2.2.1]
  exact Drifting.split_spin ht.2.1 ht.2.2.1

lemma inertia : inertiaAt M f τ = outerMass M * ‖jacobi M f τ‖^2 := by
  rw [Echo.size_eq,Echo.inside,j.zero]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
  rfl

lemma expansion :
    dilationAt M f τ = outerMass M * ⟪jacobi M f τ,deriv (jacobi M f) τ⟫ := by
  have h : IsLocalMin (Echo.inside M f) τ := by
    filter_upwards with t
    exact (show Echo.inside M f τ = 0 by simp [Echo.inside,j.zero]).le.trans
      (Echo.inside_nonneg M f t)
  have he := h.hasDerivAt_eq_zero (Echo.inside_first j.flight j.here j.separate)
  rw [Echo.insideD,Echo.outerD] at he
  linarith only [he]

end Site

end Impact

end Tidal.LongRange

end ThreeBody.Space
