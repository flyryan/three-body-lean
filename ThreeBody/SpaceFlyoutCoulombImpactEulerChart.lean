module

public import ThreeBody.SpaceFlyoutCoulombImpactFactorOrbit

/-! # Newton acceleration in the signed cubic clock -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
def euler (X : ℝ → E) (u : ℝ) := u • deriv X u

lemma euler_analytic (hx : AnalyticAt ℝ X 0) : AnalyticAt ℝ (euler X) 0 :=
  analyticAt_id.smul hx.deriv

lemma euler_positions {Z : ℝ → E}
    (he : ∀ᶠ u in 𝓝[≠] (0:ℝ), HasDerivAt X (Y (τ+u^3)) (τ+u^3) ∧
      HasDerivAt Y (Z (τ+u^3)) (τ+u^3)) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), let p := fun w : ℝ => X (τ+w^3)
      euler p u=(3*u^3) • Y (τ+u^3) ∧
      euler (euler p) u=(3:ℝ) • euler p u+(9*u^6) • Z (τ+u^3) := by
  let p := fun w : ℝ => X (τ+w^3)
  have h : ∀ᶠ u in 𝓝[≠] (0:ℝ), euler p u=(3*u^3) • Y (τ+u^3) := by
    filter_upwards [he] with u hu
    have hx : HasDerivAt p ((3*u^2) • Y (τ+u^3)) u :=
      hu.1.scomp u (cube_diff τ u)
    rw [euler,hx.deriv,smul_smul]
    ring_nf
  filter_upwards [he,h,eventually_eventually_nhdsWithin.mpr h,self_mem_nhdsWithin] with u hu hv hh hn
  rw [isOpen_compl_singleton.nhdsWithin_eq hn] at hh
  have hy : HasDerivAt (fun w : ℝ => Y (τ+w^3)) ((3*u^2) • Z (τ+u^3)) u :=
    hu.2.scomp u (cube_diff τ u)
  have hd : HasDerivAt (fun w : ℝ => 3*w^3) (3*(3*u^2)) u := by
    simpa using (hasDerivAt_pow 3 u).const_mul (3:ℝ)
  have hp := (hd.smul hy).congr_of_eventuallyEq (f₁:=euler p) hh
  refine ⟨hv,?_⟩
  change euler (euler p) u= (3:ℝ) • euler p u+(9*u^6) • Z (τ+u^3)
  rw [euler,hp.deriv,hv]
  module

lemma jacobi_rates (j : Site M e D f τ) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), let p := fun w : ℝ => jacobi M f (τ+w^3)
      euler p u=(3*u^3) • deriv (jacobi M f) (τ+u^3) ∧
      euler (euler p) u=(3:ℝ) • euler p u+(9*u^6) • force M f (τ+u^3) := by
  apply euler_positions
  filter_upwards [(cube_punctured τ).eventually j.vicinity] with u hu
  have h := (ordinary_edges _).mp hu.2.2.1
  have hs : 0 < separation (f (τ+u^3)) := lt_min (norm_pos_iff.mpr h.1)
    (norm_pos_iff.mpr (by rw [←neg_sub]; exact neg_ne_zero.mpr h.2.2))
  exact ⟨(Ejection.spectator_diff hu.2.1 hs).hasDerivAt,
    Ejection.spectator_law j.flight hu.1 hs⟩

lemma pair_rates (j : Site M e D f τ) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), let p := fun w : ℝ => pair (f (τ+w^3))
      euler p u=(3*u^3) • pair (deriv f (τ+u^3)) ∧
      euler (euler p) u=(3:ℝ) • euler p u+(9*u^6) • pair (M.accel (f (τ+u^3))) := by
  apply euler_positions (X:=fun t => pair (f t)) (Y:=fun t => pair (deriv f t))
    (Z:=fun t => pair (M.accel (f t)))
  filter_upwards [(cube_punctured τ).eventually j.vicinity] with u hu
  obtain ⟨_,hv,ha⟩ := hu.2.1.regular hu.2.2.1
  exact ⟨pair_deriv hv.hasDerivAt,pair_deriv ha⟩

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
