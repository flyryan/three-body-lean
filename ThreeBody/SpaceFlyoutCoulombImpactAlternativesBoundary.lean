module

public import ThreeBody.SpaceFlyoutCoulombImpactAlternativesCover

/-! # The exact ambiguity and the least order for each of two records -/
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
open ContactSeries
open Inertia (marker)
namespace Alternatives

/-- At order n the displayed motion is determined up to fixed-mass
congruence. The competing motion has no supplied energy or momentum. -/
def Identifies (n : ℕ) (M : Masses) (Q V : Triple3) (D : Set ℝ)
    (f : ℝ → Triple3) (t : ℝ) : Prop :=
  ∀ {Q' V' D' f'}, MaximalFlight M Q' V' D' f' →
    ((t∈D' ∧ Jet n (inertiaAt M f) t (inertiaAt M f') t) ↔
      FixedOrbit M Q V Q' V' D D' f f')

/-- Assumptions on two explanations of the first n coefficients, both
at a binary. The energy gap and first different coefficient are essential. -/
structure Boundary (n : ℕ) (M : Masses) (Q V Q' V' : Triple3)
    (D D' : Set ℝ) (f f' : ℝ → Triple3) (t : ℝ) : Prop where
  left : MaximalFlight M Q V D f
  right : MaximalFlight M Q' V' D' f'
  day : t∈D
  day' : t∈D'
  hit : ¬Sundman.ordinary (f t)
  base : 16≤n
  energy : M.energyOf Q V≠M.energyOf Q' V'
  same : Jet n (inertiaAt M f) t (inertiaAt M f') t
  split : ¬Jet (n+1) (inertiaAt M f) t (inertiaAt M f') t

namespace Boundary
variable (j : Boundary n M Q V Q' V' D D' f f' t)
  {Q₀ V₀ : Triple3} {D₀ : Set ℝ} {f₀ : ℝ → Triple3}
include j

theorem reverse : Boundary n M Q' V' Q V D' D f' f t := by
  exact ⟨j.right,j.left,j.day',j.day,
    same_contact j.left j.right j.day j.day' j.hit (j.same.mono (le_trans (by decide) j.base)),
    j.base,j.energy.symm,(fun i hi => (j.same i hi).symm),
    fun h => j.split (fun i hi => (h i hi).symm)⟩

lemma separated : ¬FixedOrbit M Q V Q' V' D D' f f' :=
  fun h => j.split (chart_record (h.record j.left j.right) j.left j.day _).2

theorem both (L : MaximalFlight M Q₀ V₀ D₀ f₀) :
    (t∈D₀ ∧ Jet n (inertiaAt M f) t (inertiaAt M f₀) t) ↔
      FixedOrbit M Q V Q₀ V₀ D D₀ f f₀ ∨ FixedOrbit M Q' V' Q₀ V₀ D' D₀ f' f₀ := by
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨e₁,he⟩ := arbitrary j.left j.day j.hit
    have hl : 8≤n := le_trans (by decide) j.base
    rcases he L ht (h.mono hl) with he₀|he₀
    · exact Or.inl ((sixteen_orbit j.left L he₀ j.day j.hit).mp ⟨ht,h.mono j.base⟩)
    have he' := (he j.right j.day' (j.same.mono hl)).resolve_left j.energy.symm
    exact Or.inr ((sixteen_orbit j.right L (he₀.trans he'.symm) j.day' j.reverse.hit).mp
      ⟨ht,(transfer_jet j.same h).mono j.base⟩)
  rintro (h|h)
  · exact chart_record (h.record j.left L) j.left j.day n
  obtain ⟨ht,hk⟩ := chart_record (h.record j.right L) j.right j.day' n
  exact ⟨ht,fun i hi => (j.same i hi).trans (hk i hi)⟩

theorem threshold (m : ℕ) : Identifies m M Q V D f t ↔ n<m := by
  constructor
  · intro h
    by_contra! k
    exact j.separated ((h j.right).mp ⟨j.day',j.same.mono k⟩)
  intro hm Q₀ V₀ D₀ f₀ L
  refine ⟨?_,fun h => chart_record (h.record j.left L) j.left j.day _⟩
  rintro ⟨ht,h⟩
  rcases (j.both L).mp ⟨ht,h.mono hm.le⟩ with e|e
  · exact e
  have hk := (chart_record (e.record j.right L) j.right j.day' m).2
  exact (j.split fun i hi => (h i (hi.trans hm)).trans (hk i (hi.trans hm)).symm).elim

end Boundary

end Alternatives

end Impact

end Tidal.LongRange

end ThreeBody.Space
