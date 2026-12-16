module

public import ThreeBody.SpaceFlyoutCoulombImpactSign

/-! # One exact local scalar observation determines a mass split -/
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
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}


/-- Conditions on a single possible explanation of a local record. Only this
explanation is required to have an equal pair or an extremal angle. -/
structure Rigid (p : ℝ → ℝ) (τ : ℝ) (M : Masses) (e h ι a : ℝ) : Prop
    extends Fingerprint p τ M e h ι a where
  moving : deriv p τ ≠ 0
  twins : M.m₂=M.m₃
  extremal : a=2 ∨ a= -1
  sign : Decisive p τ (signature M) h (√(marker M)) ι ∨ a*h≤0

namespace Rigid
variable (j : Rigid p τ M e h ι a)
include j

theorem inverse (k : Fingerprint p τ N e' h₀ ε b) (hn : 0 ≤ ε)
    (hr : compatible M.G N.G r) :
    h₀=h ∧ e'=e ∧ ε=ι ∧ ScaleMatch M N r ∧ a=b := by
  have hx : h₀=h := by
    rcases j.sign with he|he
    · exact (j.resolve k j.moving hn he).1
    apply j.endpoint k j.moving j.twins
    rcases j.extremal with ha|ha <;> rw [ha] at he
    · exact Or.inl ⟨ha,by linarith⟩
    exact Or.inr ⟨ha,by linarith⟩
  exact ⟨hx,j.correct k j.moving j.twins j.extremal hx hr⟩

/-- Allow even the gravitational constant to differ. Its effect is a
single scale on the masses and no ambiguity in the observed invariants. -/
theorem calibrated (H : MaximalFlight N Q V D f) (ht : τ ∈ D)
    (hp : p =ᶠ[𝓝 τ] inertiaAt N f) (hr : compatible M.G N.G r) :
    N.energyOf Q V=e ∧ spinSquare N Q V=ι ∧ Excluded N f τ (r*M.m₁) ∧
      ∃ K, Listed N K ∧ ScaleMatch M K r ∧ Fingerprint p τ K e h ι a := by
  obtain ⟨K,c,b,hK,ha,k⟩ := j.other H ht hp
  have hc : compatible M.G K.G r := by rwa [listed_gravity hK]
  obtain ⟨hh,he,hv,hm,hd⟩ := j.inverse k (sq_nonneg _) hc
  rw [hm.1] at ha
  rw [he,hv,hh,←hd] at k
  exact ⟨he,hv,ha,K,hK,hm,k⟩

/-- For fixed G there is no total mass input. The second system can
have arbitrary spatial initial data, with no geometric restriction. -/
theorem identify (H : MaximalFlight N Q V D f) (ht : τ ∈ D)
    (hp : p =ᶠ[𝓝 τ] inertiaAt N f) (hg : N.G=M.G) :
    N.energyOf Q V=e ∧ spinSquare N Q V=ι ∧ Excluded N f τ M.m₁ ∧
      ∃ K, Listed N K ∧ Echo.SamePair M K ∧ Fingerprint p τ K e h ι a := by
  have hr : compatible M.G N.G 1 := ⟨one_pos,by simp [hg]⟩
  simpa only [one_mul,same_scale] using j.calibrated H ht hp hr

end Rigid

/-- A moving contact in a region with the negative alternate spin test.
The candidate with the same readings need not be in this region. -/
theorem Sight.rigid (j : Sight M (M.energyOf Q V) D f τ d)
    (H : MaximalFlight M Q V D f)
    (hs : Single (inertiaAt M f) τ (signature M) (M.energyOf Q V)
      (internal M (M.energyOf Q V) f τ) (√(marker M)) (spinSquare M Q V))
    (hm : M.m₂=M.m₃)
    (ha : aspect (jacobi M f τ) d=2 ∨ aspect (jacobi M f τ) d= -1) :
    Rigid (inertiaAt M f) τ M (M.energyOf Q V) (internal M (M.energyOf Q V) f τ)
      (spinSquare M Q V) (aspect (jacobi M f τ) d) :=
  ⟨j.fingerprint H,hs.2.1,hm,ha,Or.inl (Or.inl hs.2.2)⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
