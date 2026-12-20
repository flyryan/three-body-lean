module

public import LinePack.Boundary

@[expose] public section
noncomputable section
namespace LineControl
open LinePack
open LineGuard Four Tilt Beam Horizon Set Filter Topology
open scoped Matrix Classical
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {X : Vec ℝ} {G : ℝ}

/-- Perturb the coefficient of the first expected monomial in each row. -/
def damage (p : Plan) : Plan :=
  {p with expected:=((p.expected.headD (0,0)).1,1)::p.expected}

def records : List Plan := [
  run14.six,
  run14.seven,
  run14.eight,
  run14.nine,
  run52.six,
  run52.seven,
  run52.eight,
  run52.nine,
  run10.seven,
  run10.eight,
  run10.nine,
  run38.seven,
  run38.eight,
  run38.nine,
  run56.seven,
  run56.eight,
  run56.nine]

set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

theorem row_0 : (damage run14.six).check=false := by decide +kernel
theorem row_1 : (damage run14.seven).check=false := by decide +kernel
theorem row_2 : (damage run14.eight).check=false := by decide +kernel
theorem row_3 : (damage run14.nine).check=false := by decide +kernel
theorem row_4 : (damage run52.six).check=false := by decide +kernel
theorem row_5 : (damage run52.seven).check=false := by decide +kernel
theorem row_6 : (damage run52.eight).check=false := by decide +kernel
theorem row_7 : (damage run52.nine).check=false := by decide +kernel
theorem row_8 : (damage run10.seven).check=false := by decide +kernel
theorem row_9 : (damage run10.eight).check=false := by decide +kernel
theorem row_10 : (damage run10.nine).check=false := by decide +kernel
theorem row_11 : (damage run38.seven).check=false := by decide +kernel
theorem row_12 : (damage run38.eight).check=false := by decide +kernel
theorem row_13 : (damage run38.nine).check=false := by decide +kernel
theorem row_14 : (damage run56.seven).check=false := by decide +kernel
theorem row_15 : (damage run56.eight).check=false := by decide +kernel
theorem row_16 : (damage run56.nine).check=false := by decide +kernel

theorem falsifications :
    records.length=17 ∧ records.all (fun r=> !(damage r).check)=true := by
  constructor
  · rfl
  simp only [records, List.all_cons, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16,
    Bool.not_false, Bool.true_and, List.all_nil]

end LineControl
