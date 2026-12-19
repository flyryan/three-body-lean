module

public import Ridge.Crossing
public import Outbound.Masses

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
variable {m : Label → ℝ} {u b : Row Label ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row Label ℝ}
open Beam Finset
open scoped Classical
open Sail

open Outbound
namespace Shape


/-- The two nonzero transverse speeds have ratio 7:2.
Choosing separation 12 makes the two diagonals 13 and 15. -/
def U : Row Label ℝ := ![![7,0,0],![-7,0,0],![2,12,0],![-2,12,0]]
def Z : V ℝ := ![0,0,1]
def B : Row Label ℝ := ![Z,Z,0,0]
def τ : Equiv.Perm Label := Four.opposite 0 2 1 3

lemma distinct : Apart U := by
  intro i j v e
  have a := congrFun e 0
  fin_cases i <;> fin_cases j <;> norm_num [U] at *

lemma normal : Z≠0 ∧ ∀ i j,(U i-U j) ⬝ᵥ Z=0 := by
  refine ⟨fun h=>?_,?_⟩
  · have e := congrFun h 2
    norm_num [Z] at e
  have t (i) : U i ⬝ᵥ Z=0 := by fin_cases i <;> norm_num [U,Z,Matrix.vec3_dotProduct]
  exact fun i j => by rw [sub_dotProduct,t,t,sub_self]

lemma not_plane (d : z≠0) (a : row U z=0) (b : row B z=0) : False := by
  have f := row_iff.mp a 0 1
  have g := row_iff.mp a 0 2
  have k := row_iff.mp b 0 2
  norm_num [U,B,Z,Matrix.vec3_dotProduct, Matrix.vecHead,Matrix.vecTail] at f g k
  apply d
  funext i
  change _=0
  fin_cases i <;> norm_num <;> linarith

lemma paired :
    Linked τ Outbound.Example.X true U ∧ Linked τ Outbound.Example.X true B := by
  have j (i) : U i=move Outbound.Example.X true (U (τ i)) ∧ B i=move Outbound.Example.X true (B (τ i)) := by
    fin_cases i <;> constructor <;> funext k <;> fin_cases k <;>
      norm_num [move,mirror,U,B,τ,Outbound.Example.X,Z,Matrix.vec3_dotProduct,Equiv.swap_apply_def,
        Four.opposite,Equiv.Perm.mul_apply]
  constructor <;> intro i k <;> rw [move_sub]
  · exact congrArg₂ (·-·) (j i).1 (j k).1
  exact congrArg₂ (·-·) (j i).2 (j k).2

lemma flat (p : Linked τ Outbound.Example.X true u) : Flat u := by
  obtain ⟨n,t,h,g⟩ := Outbound.Example.normal (u 0-u 2)
  have w (i : Label) : (u i-u (τ i)) ⬝ᵥ n=0 := by
    have a := congrArg (fun x=>x ⬝ᵥ n) (p i (τ i))
    have b : τ (τ i) = i := by fin_cases i <;> rfl
    simp only [b,move,mirror,ite_true,sub_dotProduct,smul_dotProduct,h,smul_zero,sub_zero] at a
    rw [sub_dotProduct]
    linarith
  have r := w 0
  have s := w 2
  rw [show τ 0=1 from rfl,sub_dotProduct] at r
  rw [show τ 2=3 from rfl,sub_dotProduct] at s
  rw [sub_dotProduct] at g
  have d (i : Label) : u i ⬝ᵥ n=u 0 ⬝ᵥ n := by
    fin_cases i <;> norm_num <;> linarith
  exact ⟨n,t,fun i j=> by rw [sub_dotProduct,d i,d j,sub_self]⟩

end Shape

end Ridge
