module

public import ThreeBody.SpaceFlyoutCoulombImpactJoint

/-! # Matching the samples forces escape on the competing trajectory -/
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

/-- A second run sharing a sufficiently late sample cannot have
arbitrary energy, spin, or future behavior. The cutoff may depend
on the second masses, and is independent of the second velocity. -/
theorem one_future (H : MaximalFlight M Q V D f) (ho : Outcome D f) (N : Masses) :
    ∀ᶠ s in atTop, lengthAt f s=0 →
      ∀ {P Z : Triple3} {I : Set ℝ} {g : ℝ → Triple3} {t : ℝ},
      MaximalFlight N P Z I g → t∈I → lengthAt g t=0 →
      Matches (inertiaAt M f) s (inertiaAt N g) t →
      N.energyOf P Z=M.energyOf Q V ∧ spinSquare N P Z=spinSquare M Q V ∧
      Outcome I g := by
  filter_upwards [surplus_late H ho (demand N),late H ho] with s hs hl
  intro hz P Z I g t H' ht hv hw
  obtain ⟨_,_,k⟩ := direct_print H' ht (Site.mk H'.flight ht hv).same
  have hk := (hw.symm.fingerprint k).fit
  have hj := (hl hz).1
  obtain ⟨_,he,hv'⟩ := hj.negative_alternative hk (hj.exterior_eq hk (hl hz).2.1)
    (hl hz).2.2 (sq_nonneg _)
  have hh := hw.surplus (hs hz)
  rw [←he] at hh
  exact ⟨he,hv',((Site.mk H'.flight ht hv).depart hh).outcome (Ejection.journey H') ht⟩

theorem Joint.fate (h : Joint M N f f' D' R) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight N Q' V' D' f') (ho : Outcome D f) :
    N.energyOf Q' V'=M.energyOf Q V ∧ spinSquare N Q' V'=spinSquare M Q V ∧
    Outcome D' f' := by
  obtain ⟨_,⟨_,hs,ht,hw,hv⟩,hh⟩ :=
    (h.and_eventually (first_time.eventually (one_future H ho N))).exists
  exact hh hs H' ht hv hw

lemma contrast_extreme (ha : a=2 ∨ a= -1) (hb : b=2 ∨ b= -1)
    (hh : contrast M a=contrast N b) : a=b ∧ a≠0 := by
  have hx := ratio_pos M
  have hy := ratio_pos N
  rw [contrast,contrast,div_eq_div_iff (by positivity) (by positivity)] at hh
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> constructor <;> norm_num <;> linarith

end Impact

end Tidal.LongRange

end ThreeBody.Space
