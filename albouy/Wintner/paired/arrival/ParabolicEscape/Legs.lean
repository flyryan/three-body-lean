module

public import ParabolicEscape.Cartesian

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

def links (x:Chart) : Fin 4 → Fin 4 → ℝ :=
  let u := (x 0^3)⁻¹
  let l := along (near x) x
  let r := along (far x) x
  let s := ((2:ℝ)^3)⁻¹ * along 0 x
  ![![0,u,l,l],![u,0,r,r],![l,r,0,s],![l,r,s,0]]

lemma links_value (p:0<x 0) (i j:Fin 4) :
    (√((lift x j-lift x i) ⬝ᵥ (lift x j-lift x i))^3)⁻¹=links x i j := by
  have e : ((2:ℝ)^3)⁻¹ * along 0 x =
      invCube (2*0) (2*x 3) (2*x 4) := (invCube_scale (by norm_num : (0:ℝ)<2) _ _ _).symm
  have u : ((x 0)^3)⁻¹=(√((x 0)^2)^3)⁻¹ := by rw [Real.sqrt_sq p.le]
  unfold links
  rw [u,e]
  fin_cases i <;> fin_cases j <;>
    simp [along,near,far,invCube,lift,dotProduct,Fin.sum_univ_succ, -inv_pow]
  all_goals
    apply congrArg Real.sqrt
    ring

end ParabolicEscape
