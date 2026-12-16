module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownMeasure

/-! # Square-root-free comparison of the admissible speeds. -/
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
variable {k : ℝ} {d₀ : Frame}

structure Ledger (d₀ : Frame) (k r t : ℝ) : Prop where
  center : d₀.sqU=meanSq k r t
  spread : d₀.sqV=diffSq k r t
  skew : d₀.m= -t
  mix : d₀.K=k*t^2
  ratio : d₀.G=1+r/11
  velocity : d₀.L*quotient k r t = pace k r t
  quiet : d₀.p=0 ∧ d₀.q=0

namespace Ledger
variable (l : Ledger d₀ k r t)
include l

lemma squared (h : d₀.Valid) :
    (d₀.bill*quotient k r t)^2=loadSq k r t := by
  have he : d₀.v^2=t*quotient k r t := l.spread.trans (square _ _ _)
  have ha := h.plus
  have hv := h.vne
  have hc : d₀.bill*quotient k r t=d₀.G*(k*t-t)*d₀.u*d₀.v := by
    unfold Frame.bill Frame.mixing Frame.tau
    rw [l.skew,l.mix]
    field_simp
    linear_combination -d₀.G*d₀.u*(k*t-t)*he
  rw [hc,loadSq,←l.ratio,←l.center,Frame.sqU]
  linear_combination (d₀.G*(k*t-t)*d₀.u)^2*he

theorem affordable (h : d₀.Valid) (hb : 0<quotient k r t) :
    d₀.bill≤d₀.L ↔ loadSq k r t ≤ pace k r t^2 := by
  rw [←l.squared h,←l.velocity,sq_le_sq₀ (mul_pos h.bill_pos hb).le
    (mul_nonneg h.motion hb.le),mul_le_mul_iff_left₀ hb]

lemma levels (ht : 0<t) (hu : t<1/16) (hk : 0<k) : d₀.Levels 17 := by
  obtain ⟨hs,hm⟩ := parts (det_pos ht hu hk).ne'
  rw [←l.center,←l.spread,←l.skew,Frame.pressure] at hs
  rw [←l.center,←l.spread,←l.skew,←l.mix,Frame.balance] at hm
  have h₁ : d₀.eq12=0 := by
    rw [Frame.eq12,l.ratio]
    linear_combination -hs
  refine ⟨h₁,?_,?_,?_,fun _ => ?_,by omega,by omega⟩
  · unfold Frame.eq14
    linear_combination hm
  · simp [Frame.eq15,l.quiet.1,l.quiet.2]
  · have he := Frame.energy_eq h₁
    rw [l.quiet.1,l.quiet.2,l.center,l.spread,l.skew,l.mix,square,speed_price] at he
    have hv := l.velocity
    unfold pace at hv
    linear_combination -he-7082460*t*hv
  simp [Frame.eq17,l.quiet.1,l.quiet.2]

end Ledger
end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
