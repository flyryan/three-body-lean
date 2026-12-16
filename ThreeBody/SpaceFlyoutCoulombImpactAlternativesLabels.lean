module

public import ThreeBody.SpaceFlyoutCoulombImpactAlternativesChoices

/-! # Two energy choices for any contact labels -/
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

open Ejection.Cycle (labels masses)
local notation "rot" => Ejection.Cycle.next

/-- The same two candidate energies work for every competing motion,
including an observation taken on a different date. -/
def Two (M : Masses) (p : ℝ → ℝ) (s e : ℝ) :=
  ∃ e₁ : ℝ, ∀ {Q' V' : Triple3} {D' : Set ℝ} {f' : ℝ → Triple3} {t : ℝ},
    MaximalFlight M Q' V' D' f' → t∈D' → Jet 8 p s (inertiaAt M f') t →
      M.energyOf Q' V'=e ∨ M.energyOf Q' V'=e₁

lemma Two.back (b : Two (masses M) p s e) : Two M p s e := by
  obtain ⟨e₁,h⟩ := b
  refine ⟨e₁,?_⟩
  intro Q' V' D' f' t K ht h'
  have hu : inertiaAt (masses M) (rot f')=inertiaAt M f' :=
    funext fun _ => Ejection.Cycle.spread _ _
  rw [←hu] at h'
  simpa only [Ejection.Cycle.energy] using h (cycle_maximal K) ht h'

lemma pair (H : MaximalFlight M Q V D f) (hs : s∈D)
    (hb : (f s).2.1=(f s).2.2) : Two M (inertiaAt M f) s (M.energyOf Q V) :=
  ⟨sumAt M (inertiaAt M f) s-M.energyOf Q V,
    fun K ht k => at_eight H K hs ht (collision_gap hb) k⟩

lemma back
    (h : Two (masses M) (inertiaAt (masses M) (rot f)) s
      ((masses M).energyOf (labels Q) (labels V))) : Two M (inertiaAt M f) s (M.energyOf Q V) := by
  have hu : inertiaAt (masses M) (rot f)=inertiaAt M f :=
    funext fun _ => Ejection.Cycle.spread _ _
  rw [hu,Ejection.Cycle.energy] at h
  exact h.back

/-- This bound uses no label or motion measurements. The observed
system must be at a contact and both mass lists are fixed. -/
theorem arbitrary (H : MaximalFlight M Q V D f) (hs : s∈D)
    (hb : ¬Sundman.ordinary (f s)) : Two M (inertiaAt M f) s (M.energyOf Q V) := by
  obtain ⟨_,⟨h,_⟩|⟨h,_⟩|⟨h,_⟩⟩ := (hit_iff (M:=M)).mp hb
  · exact pair H hs h
  · exact back (pair (cycle_maximal H) hs h)
  exact back (back (pair (cycle_maximal (cycle_maximal H)) hs h))

end Alternatives

end Impact

end Tidal.LongRange

end ThreeBody.Space
