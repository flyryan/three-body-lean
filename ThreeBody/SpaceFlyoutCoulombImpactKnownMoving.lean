module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownMotionCheck

/-! # Coverage of the second box criterion -/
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

namespace Narrow.Moving

variable {d₀ : Frame}

lemma locate (j : d₀.Valid)
    (h₁₂ : d₀.eq12=0) (h₁₄ : d₀.eq14=0)
    (h₁₅ : d₀.eq15=0) (h₁₆ : d₀.eq16=0) (h₁₇ : d₀.eq17=0)
    (h₁₈ : d₀.eq18=0) (h₁₉ : d₀.eq19=0)
    (hmov : d₀.p≠0 ∨ d₀.q≠0) :
    ∃ a b T D : ℝ, ExistsAt a b T D ∧
      a ∈ Icc (0:ℝ) (1/32) ∧ T ∈ Icc (0:ℝ) (1/16) ∧ D ∈ Icc (0:ℝ) (3/8) := by
  have hj := j.base h₁₂ h₁₄ h₁₆
  let T := -d₀.m
  let D := d₀.K/T
  let N := d₀.sqV/T
  have ht : 0<T := neg_pos.mpr hj.negative
  have hd : D<3/8 := hj.ratio_bound
  have hD : 0<D := div_pos ((sq_nonneg d₀.m).trans_lt hj.mix) ht
  have hloc : Narrow.Location d₀ N T D :=
    ⟨(neg_neg d₀.m).symm,(mul_div_cancel₀ _ ht.ne').symm,
      (mul_div_cancel₀ _ ht.ne').symm,ht,h₁₂⟩
  exact ⟨_,_,_,_,necessary hloc hj j.tpos hd h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ hmov,
    ⟨hj.first.le, by linarith only [hj.small,hj.second]⟩,
    ⟨ht.le,hj.skew_bound.le⟩,hD.le,hd.le⟩

end Narrow.Moving

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
