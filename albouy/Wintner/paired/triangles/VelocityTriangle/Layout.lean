module

public import VelocityTriangle.Fold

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

variable {r d z:ℝ}

theorem layout (p:0<a) (c:ℝ) (i:0<d) (j:0<r) :
    ∃ x v, Tail (coefficient a a) (direction a) (triangle d r) (net a c) x v := by
  have g:Profile (coefficient a a) (direction a) (triangle d r)
      (opening (coefficient a a)) offset (net a c) :=
    ⟨coeff_pos p p, by rw [norm_direction p,coeff_cube p p],rfl,rfl,rfl,
      by simp [net,triangle,nearX,farX,near,far],prepare p,
      fun _ s y=>net_scale a c s y,smooth_net a c i j⟩
  exact g.solution rfl rfl (by simp [net,triangle]) rfl

/-- z is the share of total mass in the second pair. -/
def points (z:ℝ) (x:Chart) : Four.Row (Fin 4) ℝ :=
  ![![-x 0/2,-z*x 3,-z*x 4],![x 0/2,-z*x 3,-z*x 4],
    ![x 2,(1-z)*x 3,(1-z)*x 4],![-x 2,(1-z)*x 3,(1-z)*x 4]]

def flatMap (z:ℝ) : Chart →ₗ[ℝ] Four.Row (Fin 4) ℝ where
  toFun:=points z
  map_add' x y:=by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [points] <;> ring
  map_smul' u x:=by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [points] <;> ring

lemma points_deriv (z:ℝ) (p:HasDerivAt h y t) :
    HasDerivAt (fun s=>points z (h s)) (points z y) t :=
  (flatMap z).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t p

lemma distinct (p:0<x 0) (q:0<x 2) (w:0<x 4) (z:ℝ) :
    Four.Apart (points z x) := by
  intro i j e f
  have u:=congrFun f 0
  have k:=congrFun f 2
  fin_cases i <;> fin_cases j <;>simp [points] at e u k <;>linarith

lemma planar (w:0<x 4) (z:ℝ) :
    ∃n:V ℝ,n≠0 ∧ ∀ i j,(points z x i-points z x j) ⬝ᵥ n=0 := by
  let n:V ℝ:=![0,x 4,-x 3]
  have g (i:Fin 4) : points z x i ⬝ᵥ n=0 := by
    fin_cases i <;> simp [points,n,dotProduct,Fin.sum_univ_succ] <;> ring
  refine ⟨n,fun e=>w.ne' (congrFun e 1),fun i j=>?_⟩
  rw [sub_dotProduct,g,g,sub_self]

end Facing

end VelocityTriangle
