module

public import ThreeBody.SpatialSideCompare

/-! # Sharp third, fourth and fifth orders with explicit initial data -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

namespace Exact

def right : List3 := ((0,0,0),(1,0,0),(0,2,0))
def rightPlus : List3 := ((0,0,1),(0,1,0),(-2,0,0))
def rightMinus : List3 := ((0,0,1),(0,-1,0),(2,0,0))

def regular : List3 := ((1,0,0),(0,1,0),(0,0,1))
def opening : List3 := ((1,2,0),(0,0,3),(1,-1,0))
def closing : List3 := ((-1,-2,0),(2,0,1),(-1,1,0))
def left : List3 := ((1,2,0),(-1,0,1),(1,-1,0))
def rightward : List3 := ((1,0,2),(1,0,-1),(-1,1,0))
def turn : List3 := ((0,1,-1),(-1,0,1),(1,-1,0))

lemma non_equilateral : ¬Equilateral (lift right) := by
  norm_num [Equilateral,lift,ThreeValues.map,vec,right,norm3]

lemma equilateral : Equilateral (lift regular) := by
  norm_num [Equilateral,lift,ThreeValues.map,vec,regular,norm3]

theorem test_three : run right rightPlus right rightMinus = .ok (some 3) := by
  norm_num [run,valid,result,compareData,equal,terms,products,dot,right,rightPlus,rightMinus]

theorem test_four : run regular opening regular closing = .ok (some 4) := by
  norm_num [run,valid,result,compareData,equal,terms,products,dot,regular,opening,closing]

theorem test_five : run regular left regular rightward = .ok (some 5) := by
  norm_num [run,valid,result,compareData,equal,terms,products,dot,regular,left,rightward]

theorem test_spin : run regular turn regular (-turn) = .ok none := by
  norm_num [run,valid,result,compareData,equal,terms,products,dot,regular,turn]

theorem three_required (M : Masses) :
    ∃ D F f g, MaximalFlight M (lift right) (lift rightPlus) D f ∧
      MaximalFlight M (lift right) (lift rightMinus) F g ∧
      ¬Observations 3 f g ∧ Observations 2 f g := by
  obtain ⟨D,F,f,g,H,K,_,hn,h⟩ := run_ok M test_three
  exact ⟨D,F,f,g,H,K,hn,h 2 (by decide)⟩

theorem four_required (M : Masses) :
    ∃ D F f g, MaximalFlight M (lift regular) (lift opening) D f ∧
      MaximalFlight M (lift regular) (lift closing) F g ∧
      ¬Observations 4 f g ∧ Observations 3 f g := by
  obtain ⟨D,F,f,g,H,K,_,hn,h⟩ := run_ok M test_four
  exact ⟨D,F,f,g,H,K,hn,h 3 (by decide)⟩

end Exact

end ThreeBody.Space.Sides
