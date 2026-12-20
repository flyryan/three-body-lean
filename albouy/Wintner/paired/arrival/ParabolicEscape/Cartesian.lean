module

public import ParabolicEscape.Ascent
public import Four.Plane
public import Four.Equations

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

/-- Ordered labels are o, i, j, k. The first two lie on
    the x-axis, while the last two are related by a half-turn. -/
def lift (x:Chart) : Four.Row (Fin 4) ℝ :=
  ![![x 1,0,0],![x 1+x 0,0,0],![x 2,x 3,x 4],![x 2,-x 3,-x 4]]

lemma lift_smul (c:ℝ) (x:Chart) : lift (c • x)=c • lift x := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [lift,mul_add]

lemma lift_cont : Continuous lift := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [lift] <;> fun_prop

lemma lift_deriv (p:HasDerivAt h y t) :
    HasDerivAt (fun s=>lift (h s)) (lift y) t := by
  rw [hasDerivAt_pi] at p ⊢
  have b (i:Fin 5) := p i
  intro i
  rw [hasDerivAt_pi]
  intro j
  fin_cases i <;> fin_cases j <;> simp [lift]
  all_goals first
    | exact b _
    | exact (b _).add (b _)
    | exact (b _).neg
    | exact hasDerivAt_const t _

lemma apart (r:0<x 0) (z:0<x 4) : Four.Apart (lift x) := by
  intro i j e f
  have u:=congrFun f 0
  have w:=congrFun f 2
  fin_cases i <;> fin_cases j <;> simp [lift] at e u w <;> linarith

lemma flat (z:0<x 4) :
    ∃n:V ℝ,n≠0 ∧ ∀ i j,(lift x i-lift x j) ⬝ᵥ n=0 := by
  let n:V ℝ:=![0,x 4,-x 3]
  have g (i:Fin 4) : lift x i ⬝ᵥ n=0 := by
    fin_cases i <;> simp [lift,n,dotProduct,Fin.sum_univ_succ] <;> ring
  refine ⟨n,fun e=>z.ne' (congrFun e 1),fun i j=>?_⟩
  rw [sub_dotProduct,g,g,sub_self]

end ParabolicEscape
