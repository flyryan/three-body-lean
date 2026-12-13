module

public import ThreeBody.FlyBox
public import ThreeBody.EscapeTide
public import ThreeBody.EscapeDrift

/-! # Two regularized states at the same time above a growing height -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape.Lift

open scoped RealInnerProductSpace

variable {L R A T δ t b : ℝ} {p q : Phase} {z w : ℝ → Phase}

def osc (p q : Phase) := ‖rate p-rate q‖^2 - innerEnergy p*‖root p-root q‖^2
def momentum (p : Phase) := area (root p) (rate p)

structure Envelope (L R T : ℝ) (z : ℝ → Phase) : Prop where
  run : Run z T
  tall : ∀ t ∈ Icc 0 T, (R+t)/L ≤ height (z t)
  small : ∀ t ∈ Icc 0 T, ‖root (z t)‖ ≤ 10
  slow : ∀ t ∈ Icc 0 T, ‖rate (z t)‖ ≤ 1
  bound : ∀ t ∈ Icc 0 T, innerEnergy (z t) ≤ -1/50
  speed_le : ∀ t ∈ Icc 0 T, ‖speed (z t)‖ ≤ L

namespace Pair

structure State (L b : ℝ) (p : Phase) : Prop where
  tall : b/L ≤ height p
  small : ‖root p‖ ≤ 10
  slow : ‖rate p‖ ≤ 1
  bound : innerEnergy p ≤ -1/50
  speed_le : ‖speed p‖ ≤ L

structure Together (L b : ℝ) (p q : Phase) : Prop where
  one : 1 ≤ L
  above : 10000*L ≤ b
  left : State L b p
  right : State L b q

def D (p q : Phase) := √(osc p q)
def Y (p q : Phase) := ‖outer p - outer q‖
def V (p q : Phase) := ‖speed p - speed q‖
def H (p q : Phase) := |innerEnergy p - innerEnergy q|

def loss (p q : Phase) (b : ℝ) := D p q/b^3 + Y p q/b^4
def motion (p q : Phase) (b : ℝ) := D p q/b^2 + Y p q/b^3

lemma together (hL : 1 ≤ L) (hR : 10000*L ≤ R)
    (P : Envelope L R T z) (Q : Envelope L R T w) (ht : t ∈ Icc 0 T) :
    Together L (R+t) (z t) (w t) :=
  ⟨hL,hR.trans (le_add_of_nonneg_right ht.1),
    ⟨P.tall _ ht,P.small _ ht,P.slow _ ht,P.bound _ ht,P.speed_le _ ht⟩,
    ⟨Q.tall _ ht,Q.small _ ht,Q.slow _ ht,Q.bound _ ht,Q.speed_le _ ht⟩⟩

end Pair

end ThreeBody.Release.Escape.Lift
