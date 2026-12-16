module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownBase

/-! # Reciprocal coordinates at nonzero mass skew -/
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

namespace Wide

def pushValue (s a b T : ℝ) := T*(1-36*(a+b))-10*s*(15*a+5*b-3)

structure Candidate (s a b T D : ℝ) : Prop where
  first : 0<a
  second : 0<b
  total : a+b≤1
  bound : 4*a*b≤(1-a-b)^2
  time : 0<T
  mix : 0<D
  small : D<1
  balance : (525+125*s*D*T)*a=225-525*b+D*T*(s*(75-375*b)+63*b*T)
  press : 0<pushValue s a b T
  mass : 278784*a*(4-3*D)^3=25*(b*T*T*pushValue s a b T)^2*D^3
  speed : 0≤Frame.speed a b (s/T) (1/(T^2*D))

variable {s a b T D m K : ℝ}

/-- Take the reciprocal absolute skew and the fraction of the quadratic
term accounted for by that skew. These variables stay bounded on the
two large branches. -/
theorem transfer (j : Frame.Base a b m K) (h₀ : s^2=1) (ht : 0<T) (hm : m=s/T) :
    Candidate s a b T (m^2/K) := by
  let D := m^2/K
  have hsq : m^2=1/T^2 := by rw [hm,div_pow,h₀]
  have hmp : 0<m^2 := by rw [hsq]; positivity
  have hk := hmp.trans j.mix
  have hd : 0<D := div_pos hmp hk
  have he : K=1/(T^2*D) := by
    unfold D
    rw [hsq]
    field_simp
  have hp : pushValue s a b T=T*Frame.pressure a b m := by
    unfold pushValue Frame.pressure
    rw [hm]
    field_simp
  change Candidate s a b T D
  refine ⟨j.first,j.second,j.total,j.angle,ht,hd,(div_lt_one hk).mpr j.mix,?_,?_,?_,?_⟩
  · have hb := j.relation
    unfold Frame.balance at hb
    rw [hm,he] at hb
    calc
      _ = 225-525*b+D*T*(s*(75-375*b)+63*b*T)+
          T^2*D*((525*(a+b)-225)*(1/(T^2*D))+(125*a+375*b-75)*(s/T)-63*b) := by
            field_simp
            ring
      _ = _ := by rw [hb]; ring
  · rw [hp]
    exact mul_pos ht j.positive
  · have h := j.gravity
    have ha : 4*K-3*m^2=(4-3*D)/(T^2*D) := by rw [he,hsq]; field_simp
    rw [ha] at h
    rw [hp]
    calc
      _ = (T^2*D)^3*(278784*a*((4-3*D)/(T^2*D))^3) := by field_simp
      _ = _ := by rw [h]; ring
  rw [←hm,←he]
  exact j.motion

theorem basic (j : Candidate s a b T D) :
    278784*a ≤ 25*(b*T*T*pushValue s a b T)^2 := by
  have ha := j.first
  have h₁ : (1:ℝ) ≤ 4-3*D := by linarith only [j.small]
  calc
    _ ≤ 278784*a*(4-3*D)^3 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁)
    _ = _ := j.mass
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ j.mix.le j.small.le)

end Wide

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
