module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownC12
public import ThreeBody.SpaceFlyoutCoulombImpactKnownC14
public import ThreeBody.SpaceFlyoutCoulombImpactKnownC16

/-! # Five necessary inequalities and two equations for an opposite-sign tie -/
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

namespace Frame

def pressure (a b m : ℝ) := 1-36*(a+b)-10*m*(15*a+5*b-3)

def balance (a b m K : ℝ) := (525*(a+b)-225)*K+(125*a+375*b-75)*m-63*b

/-- Average speed after the first linear elimination. -/
def speed (a b m K : ℝ) :=
  23020200*K*a^2*m-3100230*K*a^2+78233400*K*a*b*m+27756540*K*a*b-28224000*K*a*m
    -1095444*K*a-1834560*K*b^2*m-3100230*K*b^2-2969400*K*b*m-1095444*K*b+1464120*K*m
    -44982*K+12634650*a^2*m^3+11589480*a^2*m^2-6923700*a*b*m^3+23178960*a*b*m^2
    +1139250*a*b*m-257055*a*b+4454100*a*m^3-6181056*a*m^2+8965530*b^2*m^3
    +11589480*b^2*m^2+379750*b^2*m-257055*b^2-4953900*b*m^3-6181056*b*m^2-227850*b*m
    +113460*b+233730*m^3+772632*m^2

/-- A necessary subsystem for the first sixteen rows. -/
structure Base (a b m K : ℝ) : Prop where
  first : 0<a
  second : 0<b
  total : a+b≤1
  angle : 4*a*b≤(1-a-b)^2
  mix : m^2<K
  positive : 0<pressure a b m
  relation : balance a b m K=0
  gravity : 278784*a*(4*K-3*m^2)^3=25*b^2*(pressure a b m)^2
  motion : 0≤speed a b m K

variable {d₀ : Frame}

lemma supplies (h₁ : d₀.eq12=0) :
    pressure d₀.sqU d₀.sqV d₀.m = 11*(d₀.G-1) := by
  unfold pressure
  unfold eq12 at h₁
  linear_combination -h₁

lemma total_eq (h₁ : d₀.eq12=0) : d₀.G =
    (12-36*(d₀.sqU+d₀.sqV)-10*d₀.m*(15*d₀.sqU+5*d₀.sqV-3))/11 := by
  unfold eq12 at h₁
  linear_combination (1/11)*h₁

lemma energy_eq (h₁ : d₀.eq12=0) :
    speed d₀.sqU d₀.sqV d₀.m d₀.K =
    d₀.eq16+7082460*d₀.sqV*d₀.L+
      3541230*d₀.sqV*d₀.tau*d₀.p^2+2832984*d₀.sqV*d₀.tau*d₀.q^2 := by
  unfold speed eq16
  rw [total_eq h₁]
  ring

theorem Valid.base (j₀ : d₀.Valid) (h₁ : d₀.eq12=0) (h₂ : d₀.eq14=0)
    (h₃ : d₀.eq16=0) : Base d₀.sqU d₀.sqV d₀.m d₀.K := by
  refine ⟨j₀.apos,j₀.bpos,j₀.angle,j₀.bound,j₀.body,?_,?_,?_,?_⟩
  · rw [supplies h₁]
    exact mul_pos (by norm_num) (sub_pos.mpr j₀.total)
  · unfold balance
    unfold eq14 at h₂
    linear_combination h₂
  · rw [supplies h₁]
    linear_combination 121*j₀.gravity
  · rw [energy_eq h₁,h₃]
    have hb := j₀.bpos
    have ht := j₀.tpos
    have hL := j₀.motion
    positivity

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
