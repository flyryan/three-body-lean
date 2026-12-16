module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownNarrow
public import ThreeBody.SpaceFlyoutCoulombImpactKnownLinear18
public import ThreeBody.SpaceFlyoutCoulombImpactKnownLinear20

/-! # The remaining bounded search covers all putative ties -/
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

namespace Narrow.Location

variable {d₀ : Frame} {N T D : ℝ}

/-- The narrow coordinates are a = u², N = v²/T, T = -m,
D = K/T. The quadratic forms permit vanishing motion
and both signs of the radial slope. -/
theorem candidate (j₀ : Location d₀ N T D)
    (j : Frame.Base d₀.sqU d₀.sqV d₀.m d₀.K)
    (hτ : 0<d₀.tau) (hD : D<3/8)
    (h₁₅ : d₀.eq15=0) (h₁₆ : d₀.eq16=0) (h₁₇ : d₀.eq17=0)
    (h₁₈ : d₀.eq18=0) (h₂₀ : d₀.eq20=0) : Candidate d₀.sqU N T D := by
  have ht := j₀.pos
  have hh := j₀.skew
  have hm := j₀.mix
  have hs := j₀.square
  refine ⟨?_,?_,?_,j₀.speed j,?_⟩
  · have he := j.relation
    unfold Frame.balance at he
    rw [hh,hm,hs] at he
    have h : 0<375-525*D := by linarith only [hD]
    apply (eq_div_iff (by positivity)).2
    apply mul_left_cancel₀ ht.ne'
    linear_combination -he
  · have hp := j.positive
    unfold Frame.pressure at hp
    rw [hh,hs] at hp
    linarith only [hp]
  · have hg := j.gravity
    unfold Frame.pressure at hg
    rw [hh,hm,hs] at hg
    apply mul_left_cancel₀ (pow_pos ht 2).ne'
    linear_combination hg
  exact rules_of hτ (j₀.row15 h₁₅) (j₀.row17 h₁₇) (j₀.row18 h₁₆ h₁₈) (j₀.row20 h₁₆ h₂₀)

end Narrow.Location

namespace Frame.Valid

theorem survivors {d₀ : Frame} (j : d₀.Valid)
    (h₁₂ : d₀.eq12=0) (h₁₄ : d₀.eq14=0)
    (h₁₅ : d₀.eq15=0) (h₁₆ : d₀.eq16=0) (h₁₇ : d₀.eq17=0)
    (h₁₈ : d₀.eq18=0) (h₂₀ : d₀.eq20=0) :
    ∃ a b T D : ℝ, Narrow.Candidate a b T D ∧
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
  exact ⟨_,_,_,_,hloc.candidate hj j.tpos hd h₁₅ h₁₆ h₁₇ h₁₈ h₂₀,
    ⟨hj.first.le, by linarith only [hj.small,hj.second]⟩,
    ⟨ht.le,hj.skew_bound.le⟩,hD.le,hd.le⟩

end Frame.Valid

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
