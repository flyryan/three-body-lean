module

public import ThreeBody.SpaceFlyoutCoulombImpactActual

/-! # Reading a physical ambiguity on both sides of a collision -/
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
namespace Fork
open Multipole
variable {x' y' d' : E} {P' : Triple3} {z₁ : Imprint}
/-- Two actual launches. At the same positive time both reach the specified
binary, they agree through the stated order of the scalar observation,
differ at the very next order, and their sizes disagree everywhere on a
sufficiently small punctured interval. -/
def Split (n : ℕ) (M : Masses) (e e' t : ℝ) (x y d x' y' d' : E) : Prop :=
  ∃ Q V D f Q' V' D' f',
    Actual M e t x y d Q V D f ∧ Actual M e' t x' y' d' Q' V' D' f' ∧
    Jet n (inertiaAt M f) t (inertiaAt M f') t ∧
    ¬ Jet (n+1) (inertiaAt M f) t (inertiaAt M f') t ∧
    ∀ᶠ u in 𝓝[≠] t, u∈D ∧ u∈D' ∧ inertiaAt M f u≠inertiaAt M f' u

lemma separate (j : Actual M e t x y d Q V D f)
    (k : Actual M e' t x' y' d' Q' V' D' f')
    (h : Jet n (inertiaAt M f) t (inertiaAt M f') t)
    (h' : ¬Jet (n+1) (inertiaAt M f) t (inertiaAt M f') t) :
    Split n M e e' t x y d x' y' d' := by
  refine ⟨_,_,_,_,_,_,_,_,j,k,h,h',?_⟩
  let p := chart (inertiaAt M f) t - chart (inertiaAt M f') t
  have hp : AnalyticAt ℝ p 0 := j.regular.analytic.sub k.regular.analytic
  have he : Flat n p := (jet_flat j.regular.analytic k.regular.analytic).mp h
  have hn : iteratedDeriv (n+1) p 0 ≠ 0 := by
    intro hu
    apply h'
    apply (jet_flat j.regular.analytic k.regular.analytic).mpr
    intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · exact hu
    exact he i (by omega)
  have hl := jet_limit (n:=n+1) hp fun i hi => he i (by omega)
  have hv : ∀ᶠ u in 𝓝[≠] t, inertiaAt M f u≠inertiaAt M f' u := by
    rw [←cube_away t,Filter.eventually_map]
    filter_upwards [hl.eventually_ne (div_ne_zero hn (by positivity))] with u hu
    exact sub_ne_zero.mp (left_ne_zero_of_mul (by rw [←div_eq_mul_inv]; exact hu :
      p u * (u^(n+1))⁻¹ ≠ 0))
  filter_upwards [j.sight.vicinity,k.sight.vicinity,hv] with u hu hw hz
  exact ⟨hu.1,hw.1,hz⟩

lemma common (hx : 0<‖x‖) (M : Masses) (e : ℝ) (d : E)
    (hy : ‖y‖^2=‖w‖^2) (hv : ⟪x,y⟫=⟪x,w⟫) :
    seven M e x y d=seven M e x w d ∧ eighth M e x y d=eighth M e x w d := by
  simp only [seven,eighth,energy,curvature_eq hx,hy,hv,and_self]

end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space
