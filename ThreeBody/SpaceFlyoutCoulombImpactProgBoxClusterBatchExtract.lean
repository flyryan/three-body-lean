module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchPass

/-! # Extracting every equality from the simultaneous system -/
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

variable {q : Layout} {x : q.cells ℝ}
namespace Root
variable (r₀ : Root q x)
include r₀

lemma shape_zero (i : q.Slot) : shape (systemInput q x i)=0 := by
  let j : Fin q.dim := ⟨i.val,by unfold Layout.dim; omega⟩
  have h := r₀.vanishes j
  rw [system,dite_eq_left (show j.val<q.others+1 from i.isLt)] at h
  exact h

lemma gap_block (i : Fin q.others) (k : Fin q.width) :
    gap q.top (10+2*k.val) (systemInput q x 0) (systemInput q x i.succ)=0 := by
  have hh : q.first+q.others*q.width=q.dim := q.fits
  have hb := Nat.mul_le_mul_right q.width (show i.val+1≤q.others from i.isLt)
  rw [Nat.succ_mul] at hb
  let j : Fin q.dim := ⟨q.first+(k.val+q.width*i.val),by rw [mul_comm q.width]; omega⟩
  have hj : q.first≤j.val := Nat.le_add_right _ _
  have hm : q.others+2≤j.val := by unfold Layout.first at hj; omega
  have hn : j.val-q.first=k.val+q.width*i.val := Nat.add_sub_cancel_left _ _
  have hd : (j.val-q.first)/q.width=i.val := by
    rw [hn,Nat.add_mul_div_left _ _ q.pos,Nat.div_eq_of_lt k.isLt,zero_add]
  have he : (j.val-q.first)%q.width=k.val := by
    rw [hn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]
  have h := r₀.vanishes j
  rw [system,dite_eq_right (show ¬j.val<q.others+1 by omega),
    ite_eq_right (show j.val≠q.others+1 by omega),dite_eq_right (not_lt.mpr hj)] at h
  dsimp only at h
  rw [he,show (⟨(j.val-q.first)/q.width,q.column j (not_lt.mpr hj)⟩ : Fin q.others)=i
    from Fin.ext hd] at h
  exact h

lemma gap_zero (i : q.Slot) (n : ℕ) (h₁ : 10≤n) (h₂ : n≤q.top) (he : n%2=0) :
    gap q.top n (systemInput q x 0) (systemInput q x i)=0 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · exact sub_self _
  unfold Layout.top at h₂
  let j : Fin q.width := ⟨(n-10)/2,by omega⟩
  have h := r₀.gap_block k j
  rwa [show 10+2*j.val=n by dsimp [j]; omega] at h

end Root

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
