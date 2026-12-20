module

public import VelocityTriangle.Handed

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

lemma pair_test (x:Four.Row ι ℝ) (e:Fin 4 ≃ ι) {b:Bool} (c:Four.Apart x)
    (i:x (e 1)-x (e 0)=((x (e 1)-x (e 0)) ⬝ᵥ n) • n)
    (j:if b then x (e 2)-x (e 3)=((x (e 2)-x (e 3)) ⬝ᵥ n) • n
       else (x (e 2)-x (e 3)) ⬝ᵥ n=0) :
    (reading e x=0 ↔ b=false) ∧
    ((x (e 1)-x (e 0)) ⨯₃ (x (e 2)-x (e 3))=0 ↔ b=true) := by
  have a:=sub_ne_zero.mpr (c (e 1) (e 0) (e.injective.ne (by decide : (1:Fin 4)≠0)))
  have k:=sub_ne_zero.mpr (c (e 2) (e 3) (e.injective.ne (by decide : (2:Fin 4)≠3)))
  have p:(x (e 1)-x (e 0)) ⬝ᵥ n≠0:=fun z=>a (by rw [i,z,zero_smul])
  cases b
  · simp only [Bool.false_eq_true,ite_false] at j
    have m:reading e x=0 := by
      rw [reading,i,smul_dotProduct,dotProduct_comm n _,j,smul_zero]
    refine ⟨iff_of_true m rfl,iff_of_false ?_ (by decide)⟩
    intro v
    have w:=congrArg (fun r:V ℝ=>r ⬝ᵥ r) v
    unfold reading at m
    simp only [cross_dot_cross,m,zero_mul,sub_zero,zero_dotProduct] at w
    exact (mul_pos (dot_pos a) (dot_pos k)).ne' w
  · simp only [ite_true] at j
    have r:(x (e 2)-x (e 3)) ⬝ᵥ n≠0:=fun z=>k (by rw [j,z,zero_smul])
    refine ⟨iff_of_false ?_ (by decide),iff_of_true ?_ rfl⟩
    · rw [reading,i,smul_dotProduct,dotProduct_comm n _,smul_eq_mul]
      exact mul_ne_zero p r
    · rw [i,j,map_smul crossProduct,LinearMap.smul_apply,map_smul,cross_self,smul_zero,smul_zero]

end VelocityTriangle
