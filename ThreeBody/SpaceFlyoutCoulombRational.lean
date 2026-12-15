module

public import ThreeBody.SpaceFlyoutCoulombInitial
public import ThreeBody.SpaceFlyoutPartition

/-! # Exact rational implementation of the recurrent-contact comparisons -/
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

def gapQ (P : Positions) : Point := P.2.2 - P.2.1

def medianQ (P : Positions) : Point := (P.1-P.2.1)+(P.1-P.2.2)

def wedgeQ (p q : Point) : Point :=
  ![p 1*q 2-p 2*q 1, p 2*q 0-p 0*q 2, p 0*q 1-p 1*q 0]

def dotQ (p q : Point) : ℚ := p 0*q 0+p 1*q 1+p 2*q 2

def recurrent (p : Problem) : Bool :=
  let x := gapQ p.X
  let v := gapQ p.V
  let y := medianQ p.X
  let w := medianQ p.V
  decide (wedgeQ x v = 0 ∧ ((wedgeQ x y = 0 ∧ wedgeQ x w = 0) ∨
    (p.b = p.c ∧ dotQ y x = 0 ∧ dotQ w x = 0)))

lemma point_gapQ (P : Positions) : point (gapQ P) = pair (realize P) := by
  ext i
  simp [point,gapQ,pair,realize]

lemma point_medianQ (P : Positions) : point (medianQ P) = median (realize P) := by
  ext i
  simp [point,medianQ,median,realize]

lemma wedgeQ_zero (p q : Point) :
    wedgeQ p q = 0 ↔ moment (point p) (point q) = 0 := by
  have h : point (wedgeQ p q) = moment (point p) (point q) := by
    ext i
    fin_cases i <;> simp [point,wedgeQ,moment]
  have he : point 0 = 0 := by ext i; simp [point]
  rw [←h,←he,point_injective.eq_iff]

lemma dotQ_zero (p q : Point) :
    dotQ p q = 0 ↔ ⟪point p,point q⟫ = 0 := by
  have hh : (dotQ p q:ℝ) = ⟪point p,point q⟫ := by
    simp [point,dotQ,dot3]
  rw [←hh,Rat.cast_eq_zero]

lemma recurrent_ok (p : Problem) (hp : p.Valid) :
    recurrent p = true ↔ RepeatTest (p.system hp).physical (realize p.X) (realize p.V) := by
  simp only [recurrent,decide_eq_true_eq,wedgeQ_zero,dotQ_zero,point_gapQ,point_medianQ,
    RepeatTest,Problem.system,System.physical,Number.val_known,Rat.cast_inj]

end Tidal.LongRange

end ThreeBody.Space
