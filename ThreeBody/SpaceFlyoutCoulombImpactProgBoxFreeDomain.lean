module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreePair

/-! # Mass fractions of the two unknown-energy cases -/
@[expose] public section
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
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Free

open Lift
variable {side : Bool} {x : Point 12} {R₀ S₀ ℓ₀ : ℝ}

/-- Every mass is strictly between a tenth and 77 percent of its
system's total mass. -/
def Moderate (M : Masses) : Prop :=
  (M.total<10*M.m₁ ∧ 100*M.m₁<77*M.total) ∧
  (M.total<10*M.m₂ ∧ 100*M.m₂<77*M.total) ∧
  (M.total<10*M.m₃ ∧ 100*M.m₃<77*M.total)

/-- In both cases the unlabeled spectra are different. The second
triple has no fraction reaching two-thirds. The first has a fraction
above three-quarters. -/
structure Ranges (side : Bool) (M N : Masses) : Prop where
  second : Moderate N
  second_small : 3*N.m₁ < 2*N.total ∧ 3*N.m₂ < 2*N.total ∧ 3*N.m₃ < 2*N.total
  first_large : 3*M.total < 4*M.m₁ ∨ 3*M.total < 4*M.m₂
  ordering : if side then
    100000*M.m₁ < M.total ∧ M.m₃<M.m₁ ∧ M.m₁<M.m₂ ∧ N.m₁<N.m₃ ∧ N.m₃<N.m₂
    else Moderate M ∧ M.m₃<M.m₂ ∧ M.m₂<M.m₁ ∧ N.m₃<N.m₂ ∧ N.m₂<N.m₁

lemma share_bounds {i : Data} (j : ScaleFor i M R₀ ℓ) {u v : ℝ}
    (hs : 0 < i.g) (h₁ : u*i.g < i.h) (h₂ : i.h<v*i.g) :
    u*M.total < M.m₁ ∧ M.m₁ < v*M.total := by
  constructor
  · rw [←lt_div_iff₀ M.total_pos,fractions j]
    exact (lt_div_iff₀ hs).mpr h₁
  rw [←div_lt_iff₀ M.total_pos,fractions j]
  exact (div_lt_iff₀ hs).mpr h₂

lemma contrast_second {i : Data} (j : ScaleFor i N R₀ ℓ)
    (hw : 0 < i.w) (hu : 21*i.w^2 < 16*i.r) :
    N.m₃<N.m₂ ∧ 3*N.m₂<7*N.m₃ := by
  obtain ⟨c,hc,ec,ec'⟩ := factors j
  rw [ec] at hw
  have hn : N.m₃<N.m₂ := sub_pos.mp (pos_of_mul_pos_left hw hc.le)
  have hj : 21*(N.m₂-N.m₃)^2 < 16*(N.m₂*N.m₃) := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg c)
    rw [mul_assoc,←mul_pow,←ec,mul_assoc,←ec']
    exact hu
  refine ⟨hn,?_⟩
  by_contra! h
  nlinarith only [hj,mul_nonneg (sub_nonneg.mpr h) (show 0≤7*N.m₂-3*N.m₃ by
    linarith only [hn,N.h₃])]

lemma contrast_first {i : Data} (j : ScaleFor i M R₀ ℓ)
    (hw : i.w^2+4*i.r=1) :
    i.w*(M.m₂+M.m₃)=M.m₂-M.m₃ := by
  obtain ⟨c,hc,ec,ec'⟩ := factors j
  have hx : c*(M.m₂+M.m₃)=1 := by
    apply (sq_eq_sq₀ (mul_pos hc (add_pos M.h₂ M.h₃)).le zero_le_one).mp
    rw [ec,ec'] at hw
    linarith only [hw]
  rw [ec,mul_assoc,hx,mul_one]

namespace Root
variable (r₀ : Root side x)
include r₀

lemma second_pair (j : ScaleFor (datumB x) N R₀ ℓ) :
    N.m₃<N.m₂ ∧ 3*N.m₂<7*N.m₃ := by
  have hl := r₀.coordinates 5
  have hu := r₀.coordinates 3
  have hb : 0<x 5 ∧ x 5<405/1000 ∧ 21*x 5^2 < 16*x 3 := by
    cases side <;> norm_num [reached,floors,Matrix.cons_val] at hl hu
    all_goals
      obtain ⟨h₁,h₂⟩ := hl
      refine ⟨by linarith,by linarith,?_⟩
      first
        | nlinarith only [hu,mul_neg_of_neg_of_pos (show x 5-40421/100000<0 by linarith)
            (show 0<x 5+40421/100000 by linarith)]
        | nlinarith only [hu,mul_neg_of_neg_of_pos (show x 5-8/1000<0 by linarith)
            (show 0<x 5+8/1000 by linarith)]
  exact contrast_second j hb.1 hb.2.2

end Root

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
