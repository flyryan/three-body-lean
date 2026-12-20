module

public import VelocityTriangle.Future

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

lemma half_len (h:u≠0) : (len u/2) • unit u = (1/2:ℝ) • u := by
  have n:=(len_pos h).ne'
  rw [unit,smul_smul,show len u/2*(len u)⁻¹=1/2 by field_simp]

lemma frame (t:u ⨯₃ v ≠ 0) (e:len u=len v) :
    ∃ (a b:ℝ) (d f n:V ℝ), 0<a ∧ 0<b ∧ Ortho d f n ∧
         a • d + b • f = u ∧ a • d - b • f = v := by
  have same : u≠v := by
    rintro rfl
    exact t (cross_self _)
  have m:u+v≠0 := by
    intro g
    have i:u= -v:=eq_neg_of_add_eq_zero_left g
    apply t
    rw [i,map_neg crossProduct,LinearMap.neg_apply,cross_self,neg_zero]
  have g:(u+v) ⬝ᵥ (u-v) = 0 := by
    rw [add_dotProduct,dotProduct_sub,dotProduct_sub,←len_sq,←len_sq,dotProduct_comm v u,e]
    ring
  have z:=sub_ne_zero.mpr same
  have r:=len_pos m
  have l:=len_pos z
  refine ⟨len (u+v)/2,len (u-v)/2,_,_,_,by positivity,by positivity,square_frame m z g,?_,?_⟩
  · rw [half_len m,half_len z]
    module
  · rw [half_len m,half_len z]
    module

lemma landed (a b:ℝ) (g d f n:V ℝ) (i:Fin 4) :
    push d f n g (lift (triangle a b)) i =
      ![g,g,a • d+b • f+g,a • d-b • f+g] i := by
  fin_cases i <;> simp [push,axes_apply,lift,triangle,sub_eq_add_neg]

end VelocityTriangle
