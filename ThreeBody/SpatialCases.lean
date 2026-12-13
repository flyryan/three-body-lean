module

public import ThreeBody.SpatialRebase

/-! # Exact data for all three types of spatial collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Examples

def masses₁ : Masses := ⟨1,2,5,363/512,by norm_num,by norm_num,by norm_num,by norm_num⟩
def masses₂ : Masses := ⟨1,2,5,847/12800,by norm_num,by norm_num,by norm_num,by norm_num⟩
def masses₃ : Masses := ⟨1,2,5,363/1600,by norm_num,by norm_num,by norm_num,by norm_num⟩

def up : U := !₂[1,1,0,0]
def down : U := !₂[0,0,1,1]
def hit : U := !₂[11/20,11/10,11/5,11/10]
def upRate : U := !₂[1/4,1/4,3/4,-1/4]
def downRate : U := !₂[1/4,-3/4,1/4,1/4]
def north : E := !₂[0,0,1]
def east : E := !₂[1,0,0]
def arrow : E := !₂[16/25,12/25,-3/5]

def first : Phase := ((0,up,down),(hit,upRate,downRate))
def second : Phase := ((down,0,up),(downRate,hit,upRate))
def third : Phase := ((up,down,0),(upRate,downRate,hit))

lemma gap_up : ‖up‖^2 = 2 := by norm_num [norm4,up]
lemma gap_down : ‖down‖^2 = 2 := by norm_num [norm4,down]
lemma hit_size : ‖hit‖^2 = 121/16 := by norm_num [norm4,hit]
lemma up_size : ‖upRate‖^2 = 3/4 := by norm_num [norm4,upRate]
lemma down_size : ‖downRate‖^2 = 3/4 := by norm_num [norm4,downRate]

lemma zero_pair : B (0:U) hit = 0 := by ext i; fin_cases i <;> norm_num [B,L]
lemma edge_zero : Space.Q (0:U) = 0 := by ext i; fin_cases i <;> norm_num [Space.Q,L]

lemma projection : Space.Q up + Space.Q down = 0 := by
  ext i
  fin_cases i <;> norm_num [Space.Q,L,up,down]

lemma opposite : B up upRate + B down downRate = 0 := by
  ext i
  fin_cases i <;> norm_num [B,L,up,down,upRate,downRate]

lemma direction : ray hit = arrow := by
  rw [ray_eq,hit_size]
  ext i
  fin_cases i <;> norm_num [Space.Q,L,hit,arrow]

lemma fibers : ⟪J (0:U),hit⟫ = 0 ∧ ⟪J up,upRate⟫ = 0 ∧ ⟪J down,downRate⟫ = 0 := by
  norm_num [J,up,upRate,down,downRate,dot4]

end Examples

end ThreeBody.Space
