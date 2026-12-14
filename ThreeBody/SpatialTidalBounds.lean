module

public import ThreeBody.SpatialTidalTorque

/-! # An escape test using inner energy and three-dimensional angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

def gm (M : Masses) := M.G*(M.m₂+M.m₃)
def specific (M : Masses) (P Z : Triple3) := ‖pair Z‖^2/2 - gm M/‖pair P‖

lemma gm_pos (M : Masses) : 0 < gm M := mul_pos M.grav (add_pos M.h₂ M.h₃)

/-- L bounds the inner distance. A common upper bound w for the mass
fractions converts L into a bound on offsets from the inner barycenter. -/
structure Bounds (M : Masses) where
  L : ℝ
  w : ℝ
  v : ℝ
  j : ℝ
  length : 0 < L
  coversB : left M ≤ w
  coversC : right M ≤ w
  pace : 0 < v
  angular : 0 < j

namespace Bounds
variable (b : Bounds M)

def gap (P : Triple3) := ‖Flyout.offset M P‖ - b.w*b.L
def cap := √(gm M*b.L/2)
def work := 2*(M.G*M.m₁)*b.cap
def torque := 3/2*(M.G*M.m₁)*b.L^2
def tail (a : ℝ) (P : Triple3) := a/(2*b.v*b.gap P^2)
def surplus (P Z : Triple3) := Flyout.speed M P Z ^ 2 - 2*(M.G*M.total)/b.gap P
def minimum := floorRadius M b.j

lemma weight : 0 < b.w := lt_of_lt_of_le (right_pos M) b.coversC
lemma lower : 0 < b.minimum := floor_pos _ b.angular
lemma cap_pos : 0 < b.cap :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (gm_pos M) b.length) (by norm_num))
lemma work_pos : 0 < b.work :=
  mul_pos (mul_pos (by norm_num) (mul_pos M.grav M.h₁)) b.cap_pos
lemma torque_pos : 0 < b.torque :=
  mul_pos (mul_pos (by norm_num) (mul_pos M.grav M.h₁)) (sq_pos_of_pos b.length)

lemma cost_nonneg (ha : 0 ≤ a) (P : Triple3) : 0 ≤ b.tail a P :=
  div_nonneg ha (mul_nonneg (mul_nonneg (by norm_num) b.pace.le) (sq_nonneg _))

/-- Five inequalities on an observed state. The three-dimensional norm
of the inner angular momentum may be used regardless of orientation. -/
structure Check (P Z : Triple3) : Prop where
  clear : 0 < b.gap P
  forward : 0 < Flyout.speed M P Z
  speed_bound : b.v^2 ≤ b.surplus P Z
  binding : specific M P Z + b.tail b.work P < -(gm M/b.L)
  rotating : b.j + b.tail b.torque P ≤ ‖spin P Z‖

end Bounds

end Tidal

end ThreeBody.Space
