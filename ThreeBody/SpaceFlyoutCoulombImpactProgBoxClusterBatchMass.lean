module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchSigns

/-! # Distinguishing systems up to scaling and relabeling -/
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

namespace Batch

open Lift
variable {q : Layout} {x : q.cells ℝ} {i : q.Slot} {R₀ : ℝ}

/-- Symmetric in the three masses and invariant under common scaling. -/
noncomputable def product (M : Masses) := M.m₁*M.m₂*M.m₃/M.total^3

lemma normalized (k : ScaleFor (state q x i) M R₀ ℓ) :
    M.m₁/M.total=share q x i := by
  have hp : 0 < (state q x i).g := by
    rw [←k.full]
    exact div_pos (mul_pos M.grav M.total_pos) (pow_pos k.far _)
  rw [fractions k,div_eq_iff hp.ne']
  exact mul_comm _ _

lemma weight_eq (k : ScaleFor (state q x i) M R₀ ℓ) :
    weight (input (state q x i)) (share q x i) = product M * square (input (state q x i)) := by
  obtain ⟨c,_,hw,hr⟩ := factors k
  norm_num only [weight,square,input,Engine.mul,Engine.add,Engine.sub,num,Nat.cast_ofNat,Nat.cast_one]
  let d := state q x i
  change share q x i * (1-share q x i) * (1-share q x i) * d.r =
    product M * (d.w*d.w+4*d.r)
  rw [←normalized k,show d.r=_ from hr,show d.w=_ from hw,product]
  have hp := M.total_pos
  field_simp
  have he : M.total=M.m₁+M.m₂+M.m₃ := rfl
  rw [he]
  ring

lemma product_ne {j : q.Slot} {R₁ ℓ₁ : ℝ} (a : ScaleFor (state q x i) M R₀ ℓ)
    (b : ScaleFor (state q x j) N R₁ ℓ₁)
    (h : contrast (input (state q x i)) (input (state q x j)) (share q x i) (share q x j) ≠ 0) :
    product M ≠ product N := by
  intro he
  apply h
  unfold contrast
  rw [weight_eq a,weight_eq b,he]
  change _ * _ - _ * _ = (0:ℝ)
  ring

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
