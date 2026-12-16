module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownCubic

/-! # A second three-dimensional test for nonzero velocity projections -/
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

/-- Necessary conditions for a tie with at least one nonzero
projection onto the two contact directions. -/
structure ExistsAt (a b T D : ℝ) : Prop where
  scale : b = ((525*D-125)*a-225*D+75)/(63+(375-525*D)*T)
  pressure : 0≤1-36*(a+T*b)+10*T*(15*a+5*(T*b)-3)
  mass : 278784*a*T*(4*D-3*T)^3-25*(b*(1-36*(a+T*b)+10*T*(15*a+5*(T*b)-3)))^2=0
  speed : 0≤P3 a b T D
  det : P4 a b T*P7 a b T D-P5 a b T*P6 a b T D=0
  rule : Relation (P8 a b T D) (P9 a b T) (P10 a b T) (P11 a b T)
    (P12 a b T D) (P13 a b T D) (P14 b) (P15 b) (P7 a b T D) (-P6 a b T D)

variable {d₀ : Frame} {N T D : ℝ}

lemma necessary (j₀ : Location d₀ N T D)
    (j : Frame.Base d₀.sqU d₀.sqV d₀.m d₀.K)
    (hτ : 0<d₀.tau) (hD : D<3/8)
    (h₁₅ : d₀.eq15=0) (h₁₆ : d₀.eq16=0) (h₁₇ : d₀.eq17=0)
    (h₁₈ : d₀.eq18=0) (h₁₉ : d₀.eq19=0)
    (hmov : d₀.p≠0 ∨ d₀.q≠0) : ExistsAt d₀.sqU N T D := by
  have ht := j₀.pos
  have hh := j₀.skew
  have hm := j₀.mix
  have hs := j₀.square
  obtain ⟨hdet,s,hp,hq⟩ := fixed_scale hmov (j₀.row15 h₁₅) (j₀.row17 h₁₇)
  refine ⟨?_,?_,?_,j₀.speed j,hdet,?_⟩
  · have he := j.relation
    unfold Frame.balance at he
    rw [hh,hm,hs] at he
    have h : 0<375-525*D := by linarith only [hD]
    apply (eq_div_iff (by positivity)).2
    apply mul_left_cancel₀ ht.ne'
    linear_combination -he
  · have hy := j.positive
    unfold Frame.pressure at hy
    rw [hh,hs] at hy
    linarith only [hy]
  · have hg := j.gravity
    unfold Frame.pressure at hg
    rw [hh,hm,hs] at hg
    apply mul_left_cancel₀ (pow_pos ht 2).ne'
    linear_combination hg
  rw [←hp,←hq]
  exact homogeneous hτ (j₀.row18 h₁₆ h₁₈) (j₀.row19 h₁₆ h₁₉) s

end Narrow.Moving

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
