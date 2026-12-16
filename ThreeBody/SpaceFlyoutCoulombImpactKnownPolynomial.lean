module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownLocator
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree

/-! # A finite set of at most ten scalar candidates -/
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
open Polynomial
variable {k : ℝ}

def equation (k r : ℝ) : Polynomial ℝ := test (Polynomial.C k) (Polynomial.C r) Polynomial.X

lemma value (k r t : ℝ) : (equation k r).eval t = test k r t := by
  simp [equation,test,large,small,det]

lemma degree (k r : ℝ) : (equation k r).natDegree ≤ 10 := by
  unfold equation test large det small
  compute_degree!

lemma nonzero (k : ℝ) (hr : 0<r) : equation k r ≠ 0 := by
  intro h
  have hz := value k r 0
  rw [h,eval_zero] at hz
  simp only [test,small,zero_pow (by decide : 4≠0),zero_pow (by decide : 2≠0),
    mul_zero,zero_mul,add_zero,sub_zero] at hz
  exact (sub_neg.mpr (show (0:ℝ)<25*(2575+125*r)^2*r^2 by positivity)).ne hz.symm

/-- At most ten candidate scalar values, before applying any sign checks. -/
def candidates (k r : ℝ) : Finset ℝ :=
  (equation k r).roots.toFinset

theorem count (k r : ℝ) : (candidates k r).card ≤ 10 :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree k r))

lemma root_iff (hr : 0<r) : t∈candidates k r ↔ test k r t=0 := by
  rw [candidates,Multiset.mem_toFinset,mem_roots (nonzero k hr),IsRoot.def,value]

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
