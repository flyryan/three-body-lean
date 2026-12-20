module

public import VelocityTriangle.Lengths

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

set_option maxHeartbeats 1400000 in
theorem forces (p:0<x 0) (q:0<x 2) (l:0<a) (r:0<c) :
    Four.force ![a,a,c,c] (points (c/(a+c)) x)=
      points (c/(a+c)) (((x 0)^2)⁻¹ • direction a+net a c x) := by
  have b:=add_pos l r
  funext i j
  simp only [Four.force,length_formula p q,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [lengths,points,direction,net,nearX,farX,fall] <;>
    simp only [near,far]
  all_goals field_simp
  all_goals ring

end Facing

end VelocityTriangle
