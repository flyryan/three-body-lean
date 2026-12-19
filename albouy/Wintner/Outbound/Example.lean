module

public import Outbound.Swap

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
variable {m : Label → ℝ} {u b : Row Label ℝ} {q v : ℝ → Row Label ℝ}
  {a t : ℝ} {I : Set ℝ} {n : V ℝ}

namespace Example


def U : Row Label ℝ := ![![0,1,0],![0,-1,0],0,![3/4,0,0]]
def B : Row Label ℝ := ![![0,0,1],![0,0,-1],0,0]
def X : V ℝ := ![1,0,0]
def Y : V ℝ := ![0,1,0]
def τ : Equiv.Perm Label := Equiv.swap 0 1

lemma distinct : Apart U := by
  intro i j v e
  have a := congrFun e 0
  have b := congrFun e 1
  fin_cases i <;> fin_cases j <;> norm_num [U] at *

lemma not_plane (d : n≠0) (a : row U n=0) (b : row B n=0) : False := by
  have f := row_iff.mp a 3 2
  have g := row_iff.mp a 0 2
  have k := row_iff.mp b 0 2
  norm_num [U,B,Matrix.vec3_dotProduct] at f g k
  apply d
  funext i
  change _=0
  fin_cases i
  · exact f
  · exact g
  exact k

lemma paired :
    Linked τ X false U ∧ Linked τ X false B := by
  have j (i) : U i=move X false (U (τ i)) ∧ B i=move X false (B (τ i)) := by
    fin_cases i <;> constructor <;> funext k <;> fin_cases k <;>
      norm_num [move,mirror,U,B,τ,X,Matrix.vec3_dotProduct,Equiv.swap_apply_def]
  constructor <;> intro i k <;> rw [move_sub]
  · exact congrArg₂ (·-·) (j i).1 (j k).1
  exact congrArg₂ (·-·) (j i).2 (j k).2

lemma acceleration (m : Label → ℝ) (i : Label) (h : U i 0=0) :
    force m U i 0=m 3 * (len (U 3-U i))⁻¹^3 * (3/4) := by
  simp only [force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,h,sub_zero]
  simp [Fin.sum_univ_succ,U]

lemma dependence (m : Label → ℝ) :
    tri (row U X) (row U Y) (row (force m U) X)= -784/375 * m 3 := by
  have h : len (U 3-U 0)=5/4 := by
    rw [len,root_real,Real.sqrt_eq_iff_mul_self_eq] <;>
      norm_num [U,Matrix.vec3_dotProduct]
  have k : len (U 3-U 2)=3/4 := by
    rw [len,root_real,Real.sqrt_eq_iff_mul_self_eq] <;>
      norm_num [U,Matrix.vec3_dotProduct]
  have j : len (U 3-U 1)=5/4 := by
    rw [len,root_real,Real.sqrt_eq_iff_mul_self_eq] <;>
      norm_num [U,Matrix.vec3_dotProduct]
  have w (z : Row Label ℝ) :
      tri (row U X) (row U Y) (row z X) = 3/4 * ((-2)*(z 2 0-z 0 0)+(z 1 0-z 0 0)) := by
    norm_num [tri,cross_apply,Matrix.vec3_dotProduct,row_entry',X,Y,U,
      Matrix.vecHead,Matrix.vecTail]
    ring
  rw [w,acceleration m 0 (by rfl),acceleration m 1 (by rfl),acceleration m 2 (by rfl),h,k,j]
  ring

end Example

end Outbound
