module

public import ThreeBody.SpaceFlyoutCoulombImpactArmError

/-! # Exact expansions on the two physical arms -/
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

def Aligned (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  0 < lengthAt f t ∧ ∀ k : ℝ, k= -right M ∨ k=left M →
    Arm (reach M f t) (lengthAt f t) (aim M f t) (armLength M f t k) k

lemma combined (M : Masses) (p q : ℝ → ℝ) (a b c d u v r : ℝ)
    (h : ∀ k : ℝ, k= -right M ∨ k=left M →
      p k=a+k*b+k^2*c+k^3*d+k^4*u+k^5*v+r*q k) :
    Multipole.blend M p =
      A0 M*a+A2 M*c+A3 M*d+A4 M*u+A5 M*v+r*Multipole.blend M q := by
  rw [←combine M a b,←add_tail]
  simp only [Multipole.blend,h _ (.inl rfl),h _ (.inr rfl)]

lemma Sight.aligned_arms (j : Sight M e D f τ d) : ∀ᶠ t in 𝓝[≠] τ, Aligned M f t := by
  filter_upwards [j.arc.gap,j.arm (-right M),j.arm (left M)] with t ht hl hr
  refine ⟨ht,?_⟩
  rintro k (rfl|rfl) <;> assumption

namespace Aligned
variable (j : Aligned M f t)
include j

lemma base :
    fieldPart M f t=C0 M f t+lengthAt f t^2*C2 M f t+lengthAt f t^3*C3 M f t+
    lengthAt f t^4*C4 M f t+lengthAt f t^5*C5 M f t+
    lengthAt f t^6*Multipole.blend M (error0 M f t) := by
  let z := aim M f t
  let R := reach M f t
  let r := lengthAt f t
  rw [field_split,combined M _ (error0 M f t) R⁻¹ (r*z/R^3)
    (r^2*(L2 z (R^2)/R^5)) (r^3*(L3 z (R^2)/R^7))
    (r^4*(L4 z (R^2)/R^9)) (r^5*(L5 z (R^2)/R^11)) (r^6)
    (fun k hk => (j.2 k hk).potential)]
  simp only [C0,C2,C3,C4,C5,r,R,z]
  ring

lemma tide :
    tidePart M f t=2*lengthAt f t^2*C2 M f t+3*lengthAt f t^3*C3 M f t+
    4*lengthAt f t^4*C4 M f t+5*lengthAt f t^5*C5 M f t+
    lengthAt f t^6*Multipole.blend M (error1 M f t) := by
  let z := aim M f t
  let R := reach M f t
  let r := lengthAt f t
  rw [effect_split M j.1,combined M _ (error1 M f t) 0 (r*z/R^3)
    (2*r^2*(L2 z (R^2)/R^5)) (3*r^3*(L3 z (R^2)/R^7))
    (4*r^4*(L4 z (R^2)/R^9)) (5*r^5*(L5 z (R^2)/R^11)) (r^6)
    (fun k hk => by rw [zero_add]; exact (j.2 k hk).tidal)]
  simp only [C2,C3,C4,C5,r,R,z]
  ring

lemma move :
    applied M f t=P0 M f t+lengthAt f t^2*P2 M f t+lengthAt f t^3*P3 M f t+
    lengthAt f t^4*Multipole.blend M (error2 M f t) := by
  let z := aim M f t
  let R := reach M f t
  let r := lengthAt f t
  let n := along M f t
  let h := swell M f t
  rw [kinetic_split M j.1,combined M _ (error2 M f t) (-h/R^3) (r*(R^2*n-3*z*h)/R^5)
    (r^2*(V2 z (R^2) n h/R^7)) (r^3*(V3 z (R^2) n h/R^9)) 0 0 (r^4)
    (fun k hk => by simp only [mul_zero,add_zero]; exact (j.2 k hk).moving n h)]
  simp only [P0,P2,P3,r,R,z,n,h]
  ring

end Aligned

end Impact

end Tidal.LongRange

end ThreeBody.Space
