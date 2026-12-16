module

public import ThreeBody.SpaceFlyoutCoulombImpactJointSites

/-! # Unlabelled scalar determination for a recurrent escaping binary -/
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

open Ejection (radialSpeed weight)
variable {z₁ z₂ : ℝ}

variable {R : ℝ → ℝ → Prop}
local notation "rot" => Ejection.Cycle.next

/-- The second system is unrestricted and its labels need not correspond.
The seven measurements may be compared at different times and the
reported sequence need not include all the late contacts on either side. -/
theorem Often.weigh (h : Often M N f f' D' R) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight N Q' V' D' f') (ho : Outcome D f) (hr : compatible M.G N.G r) :
    N.energyOf Q' V'=M.energyOf Q V ∧ spinSquare N Q' V'=spinSquare M Q V ∧
      ∃ K g, Listed N K ∧ ScaleMatch M K r ∧ Joint M K f g D' R ∧
        (g=f' ∨ g=rot f' ∨ g=rot (rot f')) ∧ Outcome D' g ∧ Contacts g := by
  rcases h.cycle H H' ho with he|he|he
  · obtain ⟨he',hj,hf,hm⟩ := he.exact H H' ho hr
    exact ⟨he',hj,N,_,Inertia.self N,hm,he,Or.inl rfl,hf,he.right⟩
  · obtain ⟨he',hj,hf,hm⟩ := he.exact H (cycle_maximal H') ho hr
    rw [Ejection.Cycle.energy] at he'
    rw [spin_cycle] at hj
    exact ⟨he',hj,_,_,Or.inr (Or.inl rfl),hm,he,Or.inr (Or.inl rfl),hf,he.right⟩
  obtain ⟨he',hj,hf,hm⟩ := he.exact H (cycle_maximal (cycle_maximal H')) ho hr
  rw [Ejection.Cycle.energy,Ejection.Cycle.energy] at he'
  rw [spin_cycle,spin_cycle] at hj
  exact ⟨he',hj,_,_,Or.inr (Or.inr rfl),hm,he,Or.inr (Or.inr rfl),hf,he.right⟩

/-- Relative masses are fixed, and known G fixes all three absolute masses. -/
theorem Often.identify (h : Often M N f f' D' R) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight N Q' V' D' f') (ho : Outcome D f) (hg : M.G=N.G) :
    N.energyOf Q' V'=M.energyOf Q V ∧ spinSquare N Q' V'=spinSquare M Q V ∧
      ∃ K, Listed N K ∧ Echo.SamePair M K := by
  obtain ⟨he,hj,K,_,hk,hm,_⟩ := h.weigh H H' ho
    (show compatible M.G N.G 1 from ⟨one_pos,by simp [hg]⟩)
  exact ⟨he,hj,K,hk,same_scale.mp hm⟩

/-- With a whole scalar tail, no derivative or list of impacts has to be
presented separately. The second flight need only exist on a tail. -/
theorem from_tail (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (ho : Outcome D f) (hc : Contacts f) (ht : ∀ᶠ t in atTop, t∈D')
    (hp : inertiaAt M f =ᶠ[atTop] inertiaAt N f') (hg : M.G=N.G) :
    N.energyOf Q' V'=M.energyOf Q V ∧ spinSquare N Q' V'=spinSquare M Q V ∧
      ∃ K, Listed N K ∧ Echo.SamePair M K :=
  (Often.record H ho hc ht hp).identify H H' ho hg

end Impact

end Tidal.LongRange

end ThreeBody.Space
