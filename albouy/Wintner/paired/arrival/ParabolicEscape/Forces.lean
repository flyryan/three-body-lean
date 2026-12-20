module

public import ParabolicEscape.Legs

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix
open Tilt
variable {v:ℝ→Chart}

set_option maxHeartbeats 900000 in
/-- Exact Newton sum on the five-coordinate subspace, with separate
    actual contributions from both members of the pair. -/
theorem lift_force (p:0<x 0) (a b c:ℝ) :
    Four.force ![a,b,c,c] (lift x)=
      lift (((x 0)^2)⁻¹ • pairForce a b+regular a b c x) := by
  have g (i j:Fin 4) : (len (lift x j-lift x i))⁻¹ ^3=links x i j := by
    rw [len,root_real,inv_pow]
    exact links_value p i j
  funext i d
  simp only [Four.force,g,Fin.sum_univ_four]
  fin_cases i <;> fin_cases d <;>
    simp [links,lift,pairForce,regular,left,right,down] <;>
    simp only [far,near]
  all_goals field_simp
  all_goals ring

end ParabolicEscape
