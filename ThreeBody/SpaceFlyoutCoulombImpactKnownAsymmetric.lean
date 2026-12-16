module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownParity

/-! # An asymmetric record requires at most nineteen orders -/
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
namespace Resolution

local notation "rot" => Ejection.Cycle.next

lemma even_back (h : EvenRows (inertiaAt (Ejection.Cycle.masses M) (rot f)) s) :
    EvenRows (inertiaAt M f) s := by
  have he : inertiaAt (Ejection.Cycle.masses M) (rot f)=inertiaAt M f :=
    funext fun _ => Ejection.Cycle.spread _ _
  rwa [he] at h

/-- If an energy ambiguity survives order nineteen then every odd coefficient
of each size graph is zero, including those of arbitrarily high order. -/
theorem all_odd (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (hs : s∈D) (ht : t∈D')
    (hb : ¬Sundman.ordinary (f s))
    (h : Jet 19 (inertiaAt M f) s (inertiaAt M f') t)
    (he : M.energyOf Q V≠M.energyOf Q' V') :
    EvenRows (inertiaAt M f) s ∧ EvenRows (inertiaAt M f') t := by
  obtain ⟨_,⟨h₀,_⟩|⟨h₀,_⟩|⟨h₀,_⟩⟩ := (hit_iff (M:=M)).mp hb
  · exact paired_odd H K hs ht (collision_gap h₀) h he
  · obtain ⟨hp,hq⟩ := paired_odd (cycle_maximal H) (cycle_maximal K) hs ht
      (collision_gap h₀) (tied_back h) (energies_back he)
    exact ⟨even_back hp,even_back hq⟩
  obtain ⟨hp,hq⟩ := paired_odd (cycle_maximal (cycle_maximal H)) (cycle_maximal (cycle_maximal K))
    hs ht (collision_gap h₀) (tied_back (tied_back h)) (energies_back (energies_back he))
  exact ⟨even_back (even_back hp),even_back (even_back hq)⟩

open Alternatives

/-- Nineteen suffices whenever one odd row is known to be nonzero.
The competitor's mass list is fixed. Its energy and collision label are free. -/
theorem nineteen_orbit (H : MaximalFlight M Q V D f)
    (ht : t∈D) (hb : ¬Sundman.ordinary (f t)) (ho : ¬EvenRows (inertiaAt M f) t) :
    Identifies 19 M Q V D f t := by
  intro Q' V' D' f' K
  refine ⟨fun h => ?_,fun he => chart_record (he.record H K) H ht 19⟩
  have he : M.energyOf Q V=M.energyOf Q' V' := by
    by_contra hh
    exact ho (all_odd H K ht h.1 hb h.2 hh).1
  exact (sixteen_orbit H K he.symm ht hb).mp ⟨h.1,h.2.mono (by decide)⟩

theorem slope_orbit (H : MaximalFlight M Q V D f)
    (ht : t∈D) (hb : ¬Sundman.ordinary (f t))
    (ho : term (chart (inertiaAt M f) t) 3≠0) :
    Identifies 19 M Q V D f t :=
  nineteen_orbit H ht hb (fun h => ho (h 3 (by decide)))

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
