module

public import ThreeBody.SpaceFlyoutCoulombImpactAmbiguity
public import ThreeBody.SpaceFlyoutCoulombImpactRepeated

/-! # The sign is forced at all sufficiently late collisions of an escaping binary -/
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
/-- This second test concerns only the impossible sign choice. -/
def Single (p : ℝ → ℝ) (τ η e h ω ι : ℝ) :=
  Fit p τ η e h ω ι ∧ deriv p τ ≠ 0 ∧ ι+18*h*p τ/5 < 0

/-- Only the measured side of the comparison needs to satisfy the sign test. -/
theorem single (j : Single p τ η e h ω ι)
    (H : MaximalFlight M Q V D f) (ht : τ ∈ D) (hp : p =ᶠ[𝓝 τ] inertiaAt M f) :
    e=M.energyOf Q V ∧ ι=spinSquare M Q V ∧
      ∃ a, Slot M η ω a ∧ Excluded M f τ a := by
  obtain ⟨ha,⟨he,hi⟩|⟨_,hi⟩⟩ := one_moving H ht j.2.1 hp j.1
  · exact ⟨he.symm,hi.symm,ha⟩
  have hn : 0 ≤ spinSquare M Q V := sq_nonneg _
  rw [hi] at hn
  exact False.elim (j.2.2.not_ge hn)

lemma late_cost (H : MaximalFlight M Q V D f) (ho : Outcome D f) :
    ∀ᶠ t in atTop, spinSquare M Q V +
      18*internal M (M.energyOf Q V) f t*inertiaAt M f t/5 < 0 := by
  obtain ⟨j⟩ := channel H.flight ho.1
  have hn := j.bounded_iff.mp ho
  have hp := mul_pos (inner_pos M) (neg_pos.mpr hn)
  have h := (j.energy.neg.const_mul (innerMass M)).pos_mul_atTop hp (large_reading H ho)
  filter_upwards [h.eventually (eventually_gt_atTop (5*spinSquare M Q V/18))] with t ht
  change 5*spinSquare M Q V/18 <
    innerMass M * (-instant M (M.energyOf Q V) f t) * inertiaAt M f t at ht
  rw [internal]
  linarith only [ht]

lemma late_slope (H : MaximalFlight M Q V D f) (ho : Outcome D f) :
    ∀ᶠ t in atTop, Site M (M.energyOf Q V) D f t → deriv (inertiaAt M f) t ≠ 0 := by
  obtain ⟨_,W,_,_,_,hw,hv,_⟩ := universal H ho
  have h := ((hv.norm.pow 2).const_mul (outerMass M)).pos_mul_atTop
    (mul_pos (outer_pos M) (sq_pos_of_pos hw)) (large_reading H ho)
  filter_upwards [h.eventually (eventually_gt_atTop (spinSquare M Q V))] with t ht
  intro ht' hh
  have hx := ht'.radial_kinetic H.flight.origin (regular_start H)
  rw [H.position,H.velocity.deriv,dilationAt,hh,zero_div,zero_pow (by decide : (2:ℕ)≠0),
    zero_add,mul_comm] at hx
  exact ht.ne hx.symm

theorem late (H : MaximalFlight M Q V D f) (ho : Outcome D f) :
    ∀ᶠ t in atTop, lengthAt f t=0 →
      Single (inertiaAt M f) t (signature M) (M.energyOf Q V)
        (internal M (M.energyOf Q V) f t) (√(marker M)) (spinSquare M Q V) := by
  obtain ⟨T,_,_,hD,_⟩ := ho.1
  filter_upwards [eventually_ge_atTop T,late_cost H ho,late_slope H ho] with t ht hc hd
  intro hz
  have j := Site.mk H.flight (hD ht) hz
  exact ⟨direct_fit H j.here j.same,hd j,hc⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
