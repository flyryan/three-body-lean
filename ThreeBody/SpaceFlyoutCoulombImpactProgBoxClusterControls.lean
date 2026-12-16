module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioExact
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchSeventeen

/-! # Kernel rejection tests for all four finite families -/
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

namespace Controls

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 12500000

variable {n : ℕ}

def tiny (p : Plan n) := ({p with b := 1} : Plan n)

def moved (p : Plan n) := ({p with c := fun i => if i.val=1 then p.c i+2^236 else p.c i} : Plan n)

def reversed (p : Plan n) := ({p with B := fun i k => if k.val=0 then -(p.B i k) else p.B i k} : Plan n)

lemma fits_reversed (p : Plan n) (h : p.Fits) : (reversed p).Fits := by
  refine ⟨h.1,fun i k => ?_⟩
  simpa [reversed,apply_ite abs] using h.2 i k

lemma center_reversed (p : Plan n) (c : Circuit n n) (h : CenterOK p c) :
    CenterOK (reversed p) c := h

theorem tiny_energy : ¬(tiny Trio.SameEnergy.plan).Fits := by decide +kernel

theorem move_energy :
    ¬CenterOK (moved Trio.SameEnergy.plan) (Trio.equations true) := by decide +kernel

theorem reverse_energy :
    ¬ColumnOK (reversed Trio.SameEnergy.plan) (Trio.equations true) 0 := by decide +kernel

theorem tiny_spin : ¬(tiny Trio.SameSpin.plan).Fits := by decide +kernel

theorem move_spin :
    ¬CenterOK (moved Trio.SameSpin.plan) (Trio.equations false) := by decide +kernel

theorem reverse_spin :
    ¬ColumnOK (reversed Trio.SameSpin.plan) (Trio.equations false) 0 := by decide +kernel

theorem tiny_three : ¬(tiny Batch.Three.plan).Fits := by decide +kernel

theorem move_three :
    ¬CenterOK (moved Batch.Three.plan) (Batch.equations Batch.Three.spec) := by decide +kernel

theorem reverse_three :
    ¬Checked (reversed Batch.Three.plan) (Batch.equations Batch.Three.spec) 0 := by decide +kernel

theorem tiny_five : ¬(tiny Batch.Five.plan).Fits := by decide +kernel

theorem move_five :
    ¬CenterOK (moved Batch.Five.plan) (Batch.equations Batch.Five.spec) := by decide +kernel

theorem reverse_five :
    ¬Checked (reversed Batch.Five.plan) (Batch.equations Batch.Five.spec) 0 := by decide +kernel

end Controls

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
