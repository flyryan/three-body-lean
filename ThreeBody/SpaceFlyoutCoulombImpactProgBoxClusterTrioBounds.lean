module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioNumbers
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterEvent

/-! # Rational bounds shared by both triples -/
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

variable {keep : Bool} {x : Point 15}

namespace Root

structure Bounds (x : Point 15) : Prop where
  b0 : 129/1000 < x 0 ∧ x 0 < 134/1000
  b1 : 259/1000 < x 1 ∧ x 1 < 267/1000
  b4 : 910/1000 < x 4 ∧ x 4 < 920/1000
  b6 : 0 < x 6 ∧ x 6 < 1
  b7 : 0 < x 7 ∧ x 7 < 1
  b8 : 70/1000 < x 8 ∧ x 8 < 71/1000
  b9 : 170/1000 < x 9 ∧ x 9 < 320/1000
  b10 : 100/1000 < x 10 ∧ x 10 < 112/1000
  b11 : 148/1000 < x 11 ∧ x 11 < 171/1000
  b14 : 0 < x 14 ∧ x 14 < 1

variable (j : Root keep x)
include j

theorem bounds : Bounds x := by
  constructor
  · have h := j.coordinates 0
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]
  · have h := j.coordinates 1
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]
  · have h := j.coordinates 4
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]
  · have h := j.coordinates 6
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]
  · have h := j.coordinates 7
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]
  · have h := j.coordinates 8
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]
  · have h := j.coordinates 9
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]
  · have h := j.coordinates 10
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]
  · have h := j.coordinates 11
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]
  · have h := j.coordinates 14
    cases keep <;> norm_num [reached,floors,Matrix.cons_val] at h <;> constructor <;> linarith only [h]

lemma product : 0 < x 10*x 9 ∧ x 10*x 9 < 36/1000 := by
  have hu := j.bounds.b9
  have hv := j.bounds.b10
  constructor
  · exact mul_pos (by linarith) (by linarith)
  nlinarith only [hu,hv,mul_neg_of_neg_of_pos (show x 10-112/1000<0 by linarith)
    (show 0<x 9 by linarith)]

lemma forces : 351/1000 < ga x ∧ ga x < 357/1000 ∧
    307/1000 < gc keep x ∧ gc keep x < 357/1000 := by
  have h := j.bounds.b0
  have hm := j.product
  have h₁ : 351/1000 < ga x ∧ ga x < 357/1000 := by
    unfold ga
    constructor <;> linarith only [h]
  refine ⟨h₁.1,h₁.2,?_⟩
  cases keep
  · have h₀ := j.coordinates 9
    have h₉ := j.bounds.b10
    norm_num [reached,floors,Matrix.cons_val] at h₀
    have h₂ : x 10*x 9<22/1000 := by
      nlinarith only [h₀,h₉,mul_neg_of_neg_of_pos (show x 10-112/1000<0 by linarith)
        (show 0<x 9 by linarith)]
    norm_num [gc]
    constructor <;> linarith only [h₁,h₂,hm]
  norm_num [gc]
  constructor <;> linarith only [h₁,hm]

lemma speed_bound : x 8 ≤ vc keep x ∧ vc keep x < 15/100 := by
  have h := j.bounds.b8
  have hm := j.product
  constructor <;> cases keep <;> norm_num [vc,gc] <;> linarith only [h,hm]

end Root

end Trio

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
