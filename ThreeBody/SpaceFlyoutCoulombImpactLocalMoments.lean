module

public import ThreeBody.SpaceFlyoutCoulombImpactHarmonics

/-! # Quadratic motion of the numerator harmonics -/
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

namespace Multipole

def H3 (z S n h : ℝ) := (15*z^2-3*S)*n/2-3*z*h

lemma second (j : Time2 τ p a b c) (k : Time2 τ q s (2*h) r) :
    Time2 τ (fun t => L2 (p t) (q t)) (L2 a s) (3*a*b-h) ((3*(b^2+2*a*c)-r)/2) := by
  have hh := ((j.sq.scale 3).sub k).scale (1/2)
  simp only [show ∀ x y, L2 x y = 1/2*(3*x^2-y) from fun x y => by rw [L2];ring]
  apply hh.simplify <;> ring

lemma third (j : Time2 τ p a b c) (k : Time2 τ q s (2*h) r) :
    ∃ d, Time2 τ (fun t => L3 (p t) (q t)) (L3 a s) (H3 a s b h) d := by
  have hh := (((j.sq.mul j).scale 5).sub ((k.scale 3).mul j)).scale (1/2)
  simp only [show ∀ x y, L3 x y=1/2*(5*(x^2*x)-3*y*x) from fun x y => by rw [L3];ring]
  refine ⟨_,hh.simplify rfl ?_ rfl⟩
  rw [H3]
  ring

lemma fourth (j : Time2 τ p a b c) (k : Time2 τ q s (2*h) r) :
    ∃ u v, Time2 τ (fun t => L4 (p t) (q t)) (L4 a s) u v := by
  have hh := ((((j.sq.sq).scale 35).sub ((k.scale 30).mul j.sq)).add (k.sq.scale 3)).scale (1/8)
  simp only [show ∀ x y, L4 x y=1/8*(35*(x^2)^2-30*y*x^2+3*y^2) from fun x y => by rw [L4];ring]
  exact ⟨_,_,hh⟩

end Multipole

lemma Sight.fifth (j : Sight M e D f τ d) :
    Tendsto (C5 M f) (𝓝[≠] τ)
      (𝓝 (A5 M*(L5 ⟪jacobi M f τ,d⟫ (reach M f τ^2)/reach M f τ^11))) := by
  have hp := j.aim_limit
  have hq := j.reach_limit
  have hL : Tendsto (fun t => L5 (aim M f t) (reach M f t^2)) (𝓝[≠] τ)
      (𝓝 (L5 ⟪jacobi M f τ,d⟫ (reach M f τ^2))) := by
    unfold L5
    exact (((((hp.pow 5).const_mul 63).sub (((hq.pow 2).const_mul 70).mul (hp.pow 3))).add
      ((((hq.pow 2).pow 2).const_mul 15).mul hp))).div_const 8
  exact (hL.div (hq.pow 11) (pow_pos j.radius_pos _).ne').const_mul (A5 M)

end Impact

end Tidal.LongRange

end ThreeBody.Space
