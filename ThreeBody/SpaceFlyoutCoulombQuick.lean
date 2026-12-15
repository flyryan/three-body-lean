module

public import ThreeBody.SpaceFlyoutCoulombCap

/-! # Five rational signs evaluated without a reciprocal or a square root oracle -/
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
open Enclosures hiding Point point
open Search (Positions Point point realize)
variable {p : Problem} {m : ℕ}

open BoundedPair (Trial Five spare)

def watchQ (p : Problem) (P : Positions) : Point :=
  fun i => (p.b+p.c)*(P.1 i-P.2.1 i)-p.c*(P.2.2 i-P.2.1 i)

def fiveQ (p : Problem) (u : ℚ) : Bool :=
  let b := p.b+p.c
  let m := p.a+p.b+p.c
  let x := gapQ p.X
  let y := watchQ p p.X
  let V := sqQ y
  let d := dotQ y (watchQ p p.V)
  let s := p.a*d^2-2*u*m*b*V
  let w := p.g*p.a*p.b+p.g*p.b*p.c+p.g*p.a*p.c
  decide ((2*b)^2*sqQ x < V ∧ 0 < d ∧ (4*(p.g*m)*b^3)^2*V < (d^2)^2 ∧
    0 < s ∧ (4*w*m*b^2)^2*V < s^2)

def quick (p : Problem) (n : ℕ) : Option Bool :=
  if p.Valid ∧ fiveQ p (capQ p n) = true then some (recurrent p) else none

lemma watchQ_value (hp : p.Valid) (P : Positions) :
    point (watchQ p P) = Detection.observer (p.system hp).physical (realize P) := by
  ext i
  simp [point,watchQ,Detection.observer,Problem.system,System.physical,Number.val_known,
    realize,pair]

lemma fiveReal (a b m g u w x y d : ℚ) :
    ((2*b)^2*x < y ∧ 0 < d ∧ (4*g*b^3)^2*y < (d^2)^2 ∧
      0 < a*d^2-2*u*m*b*y ∧ (4*w*m*b^2)^2*y < (a*d^2-2*u*m*b*y)^2) ↔
      Five a b m g u w x y d := by
  have hh : Five a b m g u w x y d ↔
      ((2*(b:ℝ))^2*x < y ∧ 0 < (d:ℝ) ∧ (4*(g:ℝ)*b^3)^2*y < ((d:ℝ)^2)^2 ∧
        0 < (a:ℝ)*d^2-2*u*m*b*y ∧
        (4*(w:ℝ)*m*b^2)^2*y < ((a:ℝ)*d^2-2*u*m*b*y)^2) := by
    constructor
    · exact fun h => ⟨h.size,h.out,h.fast,h.room,h.surplus⟩
    exact fun ⟨i,j,k,l,o⟩ => ⟨i,j,k,l,o⟩
  rw [hh]
  norm_cast

lemma fiveQ_value (hp : p.Valid) (u : ℚ) :
    fiveQ p u = true ↔
      Trial (p.system hp).physical u (realize p.X) (realize p.V) := by
  unfold fiveQ
  dsimp only
  rw [decide_eq_true_eq,fiveReal]
  simp only [sqQ,dotQ_value,point_gapQ,watchQ_value hp,
    Rat.cast_add,Rat.cast_mul,Trial,BoundedPair.Test,Detection.gravity,Ejection.weight,
    Problem.system,System.physical,Number.val_known,Masses.total]

end Tidal.LongRange

end ThreeBody.Space
