module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoMonopole

/-! # Normalized coefficients with a common denominator at the instant of contact -/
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

def pedestal (M : Masses) (f : ℝ → Triple3) (τ : ℝ) (i k : ℕ) (a : ℝ) :=
  binding M^i*a/reach M f τ^k

lemma Site.thaw (j : Site M e D f τ) (p : ℝ → ℝ) (i k : ℕ) (a : ℝ) (t : ℝ) :
    pedestal M f τ i k a*p t*(reach M f τ/reach M f t)^k =
      binding M^i*(a*(p t/reach M f t^k)) := by
  rw [pedestal,div_pow,div_mul_eq_mul_div,←mul_div_assoc,div_mul_cancel₀]
  · ring
  exact (pow_pos (show 0 < reach M f τ from j.radius_pos) _).ne'

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l


lemma combine {i k : ℕ} {v : ℝ}
    (h : Diff τ n (fun t => pedestal M f τ (i+1) (k+1) a*p t)
      (fun t => pedestal N f' τ (i+1) (k+1) b*q t) c)
    (hp : Tendsto p (𝓝[≠] τ) (𝓝 r))
    (hq : Tendsto q (𝓝[≠] τ) (𝓝 v)) (hn : n≤5) :
    Diff τ (2*(i+1)+n)
      (fun t => lengthAt f t^(i+1)*(a*(p t/reach M f t^(k+1))))
      (fun t => lengthAt f' t^(i+1)*(b*(q t/reach N f' t^(k+1)))) (α^(i+1)*c) := by
  have hh := l.freeze h (hp.const_mul _) k (by omega)
  apply l.restore _ ⟨_,(hq.div (l.k.reach_limit.pow (k+1))
    (pow_pos l.k.radius_pos _).ne').const_mul b⟩ hn
  exact hh.eq (Eventually.of_forall (l.j.thaw p _ _ a)) (Eventually.of_forall (l.k.thaw q _ _ b))

lemma ratio : swell M f τ/reach M f τ^2=swell N f' τ/reach N f' τ^2 := by
  have hh : ∀ (R : Masses) (g : ℝ → Triple3),
      swell R g τ/reach R g τ^2 =
        (outerMass R*swell R g τ)/(outerMass R*reach R g τ^2) :=
    fun R _ => (mul_div_mul_left _ _ (outer_pos R).ne').symm
  rw [hh M,hh N,swell,reach,swell,reach,←l.j.inertia,←l.k.inertia,
    ←l.j.expansion,←l.k.expansion,l.dilations,l.sizes]

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
