module

public import VelocityTriangle.Layout

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
variable {d f n u v w g : V ℝ} {ι:Type} {q p : ℝ→Four.Row ι ℝ} {M:ι→ℝ} {I:Set ℝ}

namespace Facing

def lengths (x:Chart) : Fin 4 → Fin 4 → ℝ :=
  let u:=(x 0^3)⁻¹
  let l:=along (far x) x
  let r:=along (near x) x
  let m:=((2*x 2)^3)⁻¹
  ![![0,u,l,r],![u,0,r,l],![l,r,0,m],![r,l,m,0]]

set_option maxHeartbeats 700000 in
theorem length_formula (p:0<x 0) (q:0<x 2) (z:ℝ) (i j:Fin 4) :
    (len (points z x j-points z x i))⁻¹ ^3=lengths x i j := by
  have u : ((x 0)^3)⁻¹=(√((x 0)^2)^3)⁻¹ := by rw [Real.sqrt_sq p.le]
  have v : ((2*x 2)^3)⁻¹=(√((2*x 2)^2)^3)⁻¹ := by rw [Real.sqrt_sq (by positivity)]
  rw [len,root_real,inv_pow]
  unfold lengths
  rw [u,v]
  fin_cases i <;> fin_cases j <;>
    simp [points,dotProduct,Fin.sum_univ_succ,along,far,near,invCube,-inv_pow]
  all_goals
    apply congrArg Real.sqrt
    ring

end Facing

end VelocityTriangle
