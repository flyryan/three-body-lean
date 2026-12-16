module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioBounds

/-! # Feasibility of all three contact data -/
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
namespace Cluster

namespace Trio

open Lift
variable {keep : Bool} {x : Point 15}

lemma low_b (x : Point 15) (n : ℕ) (hn : n<10) :
    (one x).coefficient n=(two x).coefficient n := by
  interval_cases n <;> rfl

lemma low_c (keep : Bool) (x : Point 15) (n : ℕ) (hn : n<10) :
    (one x).coefficient n=(three keep x).coefficient n := by
  interval_cases n <;> try rfl
  all_goals norm_num [Data.coefficient,Data.c6,Data.c8,Data.c9,datum,one,three,vc]
  ring

namespace Root
variable (j : Root keep x)
include j

theorem ready_a : Ready (one x) := by
  have h := j.bounds
  have hv : 0 < (one x).V := by change 0 < x 8; linarith only [h.b8]
  refine ⟨possible rfl rfl rfl ?_ ?_ ?_ hv ?_ j.balances.1 ?_,rfl,rfl,rfl,hv⟩
  · change 0 < x 0
    linarith only [h.b0]
  · change x 0 < ga x
    linarith only [h.b0,j.forces]
  · change 0 < x 10
    linarith only [h.b10]
  · change x 6^2 ≤ 1
    nlinarith only [h.b6,mul_nonneg (sub_nonneg.mpr h.b6.2.le) h.b6.1.le]
  have hw := j.balances.2.2.2.1
  norm_num [shape,square,input,one,datum,ga,num,Engine.add,Engine.sub,Engine.mul]
  rw [←sq,hw]
  ring

theorem ready_b : Ready (two x) := by
  have h := j.bounds
  have hv : 0 < (two x).V := by change 0 < x 8; linarith only [h.b8]
  refine ⟨possible rfl rfl rfl ?_ ?_ ?_ hv ?_ j.balances.2.1
    j.balances.2.2.2.2.1,rfl,rfl,rfl,hv⟩
  · change 0 < x 1
    linarith only [h.b1]
  · change x 1 < ga x
    linarith only [h.b1,j.forces]
  · change 0 < x 10
    linarith only [h.b10]
  change x 7^2 ≤ 1
  nlinarith only [h.b7,mul_nonneg (sub_nonneg.mpr h.b7.2.le) h.b7.1.le]

theorem ready_c : Ready (three keep x) := by
  have h := j.bounds
  have hv : 0 < (three keep x).V := by
    change 0 < vc keep x
    linarith only [h.b8,j.speed_bound]
  refine ⟨possible rfl rfl rfl ?_ ?_ ?_ hv ?_ j.balances.2.2.1
    j.balances.2.2.2.2.2,rfl,rfl,rfl,hv⟩
  · change 0 < x 11
    linarith only [h.b11]
  · change x 11 < gc keep x
    linarith only [h.b11,j.forces]
  · change 0 < x 10
    linarith only [h.b10]
  change x 14^2 ≤ 1
  nlinarith only [h.b14,mul_nonneg (sub_nonneg.mpr h.b14.2.le) h.b14.1.le]

end Root

end Trio

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
