module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownSingle

/-! # Two short algebraic obstructions for a mass-specific order. -/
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
open Narrow

/-- Squared cosine difference per unit of the positive parameter. -/
def quotient (k r t : ℝ) := small k r t/det k t

def scaleError (k r t : ℝ) :=
  278784*meanSq k r t*t*(4*(k*t)-3*t)^3-25*(quotient k r t*r)^2

lemma square (k r t : ℝ) : diffSq k r t = t*quotient k r t := by
  rw [diffSq,quotient,mul_div_assoc]

lemma scale_formula (k r t : ℝ) (h : det k t≠0) :
    scaleError k r t * det k t^2 = test k r t := by
  unfold scaleError meanSq quotient test
  field_simp

def residual (k r t : ℝ) :=
  P8 (meanSq k r t) (quotient k r t) t (k*t)

def minor (k r t : ℝ) :=
  let m := meanSq k r t
  let n := quotient k r t
  P4 m n t*P7 m n t (k*t) - P5 m n t*P6 m n t (k*t)

/-- A motion persisting to order 18 either already works with
stationary data, or it needs a vanishing two-by-two minor.
Only the former case can persist to order 19. -/
structure Required (n : ℕ) (k r t : ℝ) : Prop where
  scale : scaleError k r t=0
  root : residual k r t=0 ∨ (n<19 ∧ minor k r t=0)

variable {d₀ : Frame} {k : ℝ}

lemma place (j : Standard M ℓ d₀) (l : d₀.Levels n) :
    Location d₀ (quotient (curvature M) (offset M) (-d₀.m))
      (-d₀.m) (curvature M*(-d₀.m)) := by
  refine ⟨(neg_neg _).symm,?_,?_,(j.location l).1,l.r12⟩
  · rw [j.mix_ratio l]
    ring
  rw [(j.angles l).2,square]

theorem required (j : Standard M ℓ d₀) (l : d₀.Levels n) (hn : 18≤n) :
    Required n (curvature M) (offset M) (-d₀.m) := by
  obtain ⟨hp,hu,_⟩ := j.location l
  have hd := (det_pos hp hu (curvature_pos M)).ne'
  constructor
  · have hm := (root_iff (offset_pos M)).mp (j.candidate l)
    exact (mul_eq_zero.mp ((scale_formula _ _ _ hd).trans hm)).resolve_right (pow_ne_zero _ hd)
  have h₀ := place j l
  unfold residual minor
  rw [←(j.angles l).1]
  by_cases hz : d₀.p=0 ∧ d₀.q=0
  · left
    simpa only [form,hz.1,hz.2,mul_zero,add_zero] using h₀.row18 l.r16 (l.r18 hn)
  right
  have ht : n<19 := lt_of_not_ge (fun h => hz ((l.lower h).quiet j.valid))
  exact ⟨ht,(Moving.fixed_scale (not_and_or.mp hz) (h₀.row15 l.r15)
    (h₀.row17 (l.r17 (by omega)))).1⟩

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
