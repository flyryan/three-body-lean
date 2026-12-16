module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownLedger

/-! # Building an admissible stationary frame from a scalar root. -/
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

namespace Locator

lemma aligned (M : Masses) (hb : 0<b) : (oriented M b)^2=b := by
  unfold oriented
  split <;> simp only [neg_sq,Real.sq_sqrt hb.le]

lemma same_sign (M : Masses) (ha : 0<a) (hb : 0<b) : 0 < oriented M a*oriented M b := by
  unfold oriented
  split
  · positivity
  rw [neg_mul_neg]
  positivity

lemma energy_sign (hc : contrast M≠0) (hb : 0<b) (ht : 0<t) :
    0 < -(contrast M*oriented M b)/t := by
  apply div_pos _ ht
  apply neg_pos.mpr
  unfold oriented
  split
  · exact mul_neg_of_neg_of_pos ‹_› (Real.sqrt_pos.mpr hb)
  exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (le_of_not_gt ‹_›) (Ne.symm hc))
    (neg_lt_zero.mpr (Real.sqrt_pos.mpr hb))

variable {d₀ : Frame} {k : ℝ}

lemma Ledger.valid (l : Ledger d₀ k r t) (h : Room k r t) (hk : 1<k)
    (hr : 0<r) (hi : 0<d₀.size) (ha : 0<d₀.A) (hm : 0<d₀.u*d₀.v) :
    d₀.Valid := by
  have ht := h.time
  have hu := h.narrow
  have hb := h.spread
  refine ⟨hi,ha,hm,?_,?_,?_,?_,?_,?_⟩
  · rw [l.skew,l.mix,neg_sq]
    exact lt_mul_of_one_lt_left (sq_pos_of_pos ht) hk
  · rw [l.ratio]
    linarith only [hr]
  · exact nonneg_of_mul_nonneg_left (l.velocity.symm ▸ h.motion) hb
  · rw [l.center,l.spread]
    linarith only [hu]
  · rw [l.center,l.spread]
    nlinarith only [hu,sq_nonneg (meanSq k r t-diffSq k r t)]
  rw [l.center,l.spread,l.mix,l.skew,l.ratio]
  exact conversion h.equation

namespace Room
variable (j : Room (curvature M) (offset M) t)
include j

lemma positive : 0<diffSq (curvature M) (offset M) t := by
  rw [square]
  exact mul_pos j.time j.spread

lemma ledger (ℓ : ℝ) :
    Ledger (seed M ℓ t) (curvature M) (offset M) t := by
  exact ⟨aligned M j.center,aligned M j.positive,rfl,rfl,weight_formula M,
    cost j.time.ne' j.spread.ne',rfl,rfl⟩

lemma valid (hl : 0<ℓ) (hk : 1<curvature M) : (seed M ℓ t).Valid :=
  (j.ledger ℓ).valid j hk (offset_pos M)
    (mul_pos (outer_pos M) (sq_pos_of_pos hl))
    (energy_sign ((bent M).mp hk) j.positive j.time)
    (same_sign M j.center j.positive)

end Room
end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
