module

public import ThreeBody.SpaceFlyoutCoulombImpactAlternativesLabels

/-! # Order sixteen covers at most two fixed-mass orbits -/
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

theorem same_contact (H : MaximalFlight M Q V D f) (K : MaximalFlight M Q' V' D' f')
    (hs : s∈D) (ht : t∈D') (hb : ¬Sundman.ordinary (f s))
    (hj : Jet 4 (inertiaAt M f) s (inertiaAt M f') t) : ¬Sundman.ordinary (f' t) := by
  obtain ⟨a,ha⟩ := (hit_iff (M:=M)).mp hb
  obtain ⟨_,h₀⟩ := pulse_of H hs ha
  have hu := hj.pulse (recordAt H (regular_launch H) hs)
    (recordAt K (regular_launch K) ht) h₀
  exact fun ho => hu.1.ne' (tendsto_nhds_unique hu.2 (bounded_sensor K.flight ht ho))

/-- The maximal physical orbits matching this observation are covered
by the original orbit and at most one other, modulo the allowed frame
changes and permutations that preserve the mass labels. -/
def Cover (M : Masses) (Q V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  ∃ Q₁ V₁ D₁ f₁, MaximalFlight M Q₁ V₁ D₁ f₁ ∧ t∈D₁ ∧
    Jet 16 (inertiaAt M f) t (inertiaAt M f₁) t ∧
    ∀ {Q' V' D' f'}, MaximalFlight M Q' V' D' f' → t∈D' →
      Jet 16 (inertiaAt M f) t (inertiaAt M f') t →
        FixedOrbit M Q V Q' V' D D' f f' ∨ FixedOrbit M Q₁ V₁ Q' V' D₁ D' f₁ f'

theorem at_most_two (H : MaximalFlight M Q V D f) (ht : t∈D)
    (hb : ¬Sundman.ordinary (f t)) : Cover M Q V D f t := by
  obtain ⟨e₁,he⟩ := arbitrary H ht hb
  by_cases h : ∃ Q₁ V₁ D₁ f₁, MaximalFlight M Q₁ V₁ D₁ f₁ ∧ t∈D₁ ∧
      Jet 16 (inertiaAt M f) t (inertiaAt M f₁) t ∧ M.energyOf Q₁ V₁=e₁
  · obtain ⟨Q₁,V₁,D₁,f₁,J,h₁,k,hk⟩ := h
    refine ⟨Q₁,V₁,D₁,f₁,J,h₁,k,?_⟩
    intro Q' V' D' f' K h₂ l
    rcases he K h₂ (l.mono (by decide : 8≤16)) with ha|ha
    · exact Or.inl ((sixteen_orbit H K ha ht hb).mp ⟨h₂,l⟩)
    have hl := same_contact H J ht h₁ hb (k.mono (by decide : 4≤16))
    exact Or.inr ((sixteen_orbit J K (ha.trans hk.symm) h₁ hl).mp ⟨h₂,transfer_jet k l⟩)
  refine ⟨Q,V,D,f,H,ht,(fun _ _ => rfl),?_⟩
  intro Q' V' D' f' K h₂ l
  have hq := (he K h₂ (l.mono (by decide : 8≤16))).resolve_right
    (fun eq => h ⟨_,_,_,_,K,h₂,l,eq⟩)
  exact Or.inl ((sixteen_orbit H K hq ht hb).mp ⟨h₂,l⟩)

end Alternatives

end Impact

end Tidal.LongRange

end ThreeBody.Space
