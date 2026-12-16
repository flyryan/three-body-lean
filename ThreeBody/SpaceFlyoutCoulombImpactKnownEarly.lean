module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownReconstruct

/-! # The exact mass-ratio test for the least cutoff through seventeen. -/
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

lemma room {d₀ : Frame} (j : Standard M ℓ d₀) (l : d₀.Levels n) :
    Room (curvature M) (offset M) (-d₀.m) := by
  let k := curvature M
  let r := offset M
  let t := -d₀.m
  have jt := j.core l
  obtain ⟨ht,hu,_⟩ := j.location l
  obtain ⟨ha,hb⟩ := j.angles l
  have hp : 0 < quotient k r t := by
    apply pos_of_mul_pos_right _ ht.le
    rw [←square,←hb]
    exact j.valid.bpos
  have js := j.toFits.normal
  let o := seed M ℓ t
  rw [←j.origin l] at js
  have hv := js.valid
  have hl : Ledger o k r t := by
    rw [show o=d₀.normal from j.origin l]
    refine ⟨ha,hb,(neg_neg _).symm,j.mix_ratio l,?_,?_,rfl,rfl⟩
    · exact j.whole.trans (weight_formula M)
    rw [←j.origin l]
    exact cost ht.ne' hp.ne'
  have he : scaleError k r t=0 := by
    have hd := (det_pos ht hu (curvature_pos M)).ne'
    have hm := (root_iff (offset_pos M)).mp (j.candidate l)
    exact (mul_eq_zero.mp ((scale_formula _ _ _ hd).trans hm)).resolve_right (pow_ne_zero _ hd)
  refine ⟨ht,hu,ha ▸ j.valid.apos,hp,?_,he,?_,
    (hl.affordable hv hp).mp (hv.budget js.first)⟩
  · rw [←ha,←hb]
    exact jt.small
  rw [←hl.velocity]
  exact mul_nonneg hv.motion hp.le

/-- Exact test for a genuine energy tie through seventeen, using
only rational functions of the ratios and the scalar root. -/
theorem early_iff (M : Masses) :
    Admits M 17 ↔ 1 < curvature M ∧ ∃ t, Room (curvature M) (offset M) t := by
  constructor
  · intro h
    obtain ⟨L,hL,hc⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
    obtain ⟨d,j,l⟩ := h.standard hL hc
    exact ⟨(bent M).mpr (j.unequal l),_,room j l⟩
  rintro ⟨hk,t,h⟩
  exact h.admits hk

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
