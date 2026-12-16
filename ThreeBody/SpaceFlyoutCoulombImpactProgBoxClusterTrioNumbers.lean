module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioDigits

/-! # Three physical inputs at a common contact -/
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

noncomputable def ga (x : Point 15) := x 0+2/9
noncomputable def gc (keep : Bool) (x : Point 15) :=
  ga x - 2*x 10*x 9/(if keep then 9 else 1)
noncomputable def vc (keep : Bool) (x : Point 15) :=
  x 8 - ga x + gc keep x + 2*x 10*x 9

noncomputable def one (x : Point 15) : Data :=
  datum (x 0) (x 2) (x 4) (x 6) (x 8) (x 9) (ga x) (x 10)
noncomputable def two (x : Point 15) : Data :=
  datum (x 1) (x 3) (x 5) (x 7) (x 8) (x 9) (ga x) (x 10)
noncomputable def three (keep : Bool) (x : Point 15) : Data :=
  datum (x 11) (x 12) (x 13) (x 14) (vc keep x) (-x 9) (gc keep x) (x 10)

lemma ia_eq (x : Point 15) : ia x=input (one x) := by
  norm_num [ia,one,to_input,base,ga,num,Engine.add,Engine.byNat]

lemma ib_eq (x : Point 15) : ib x=input (two x) := by
  norm_num [ib,two,to_input,base,ga,num,Engine.add,Engine.byNat]

lemma ic_eq (keep : Bool) (x : Point 15) : ic keep x=input (three keep x) := by
  cases keep <;> norm_num [ic,three,to_input,speed3,vc,changed,gc,base,ga,
    num,Engine.sub,Engine.add,Engine.mul,Engine.byNat]

namespace Root
variable (j : Root keep x)
include j

lemma balances :
    balance (input (one x))=0 ∧ balance (input (two x))=0 ∧
    balance (input (three keep x))=0 ∧ (x 4)^2+4*x 2=1 ∧
    shape (input (two x))=0 ∧ shape (input (three keep x))=0 := by
  rw [←ia_eq,←ib_eq,←ic_eq]
  refine ⟨j.exact_eq 0,j.exact_eq 1,j.exact_eq 2,?_,j.exact_eq 4,j.exact_eq 5⟩
  have hs : x 4*x 4+4*x 2-1=0 := by
    have h : square (ia x) -ₚ num 1 = 0 := j.exact_eq 3
    simpa [square,ia,node,Engine.sub,Engine.add,Engine.mul,num] using h
  linarith only [hs]

lemma evenB (ha : 10≤n) (hb : n≤16) (he : n%2=0) :
    gap 16 n (input (one x)) (input (two x))=0 := by
  rw [←ia_eq,←ib_eq]
  let k : Fin 15 := ⟨n/2+2,by omega⟩
  have hk : k.val=n/2+2 := rfl
  have h := j.exact_eq k
  rw [system,ite_eq_right (show k≠0 by omega),ite_eq_right (show k≠1 by omega),
    ite_eq_right (show k≠2 by omega),ite_eq_right (show k≠3 by omega),
    ite_eq_right (show k≠4 by omega),ite_eq_right (show k≠5 by omega),ite_eq_right (show k≠6 by omega),
    ite_eq_left (show k.val<11 by omega),show 10+2*(k.val-7)=n by omega] at h
  exact h

lemma evenC (ha : 10≤n) (hb : n≤16) (he : n%2=0) :
    gap 16 n (input (one x)) (input (three keep x))=0 := by
  rw [←ia_eq,←ic_eq]
  let k : Fin 15 := ⟨n/2+6,by omega⟩
  have hk : k.val=n/2+6 := rfl
  have h := j.exact_eq k
  rw [system,ite_eq_right (show k≠0 by omega),ite_eq_right (show k≠1 by omega),
    ite_eq_right (show k≠2 by omega),ite_eq_right (show k≠3 by omega),
    ite_eq_right (show k≠4 by omega),ite_eq_right (show k≠5 by omega),ite_eq_right (show k≠6 by omega),
    ite_eq_right (show ¬k.val<11 by omega),show 10+2*(k.val-11)=n by omega] at h
  exact h

end Root

end Trio

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
