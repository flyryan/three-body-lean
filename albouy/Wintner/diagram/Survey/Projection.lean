module

public import Survey.Roots
public import Beam.Rail

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

noncomputable section

def relative (m : Label → ℝ) (u : Row Label ℝ) (i j : Label) :=
  (force m u i-force m u 0) ⬝ᵥ (u j-u 0)

def inner (u : Row Label ℝ) (i j : Label) :=
  (u i-u 0) ⬝ᵥ (u j-u 0)

lemma all_differences {n : V ℝ} (h : ∀ j, (u j-u 0) ⬝ᵥ n=0) (i j : Label) :
    (u i-u j) ⬝ᵥ n=0 := by
  rw [show u i-u j=u i-u 0-(u j-u 0) by abel,sub_dotProduct,h,h,sub_zero]

lemma normal {n : V ℝ} (h : ∀ j, (u j-u 0) ⬝ᵥ n=0) (m : Label → ℝ) (i : Label) :
    force m u i ⬝ᵥ n=0 := by
  simp [force,sum_dotProduct,smul_dotProduct,all_differences h]

lemma separate {r : ℝ} (p : ∀ i j,relative m u i j=r*inner u i j) (i : Label) :
    force m u i-force m u 0=r • (u i-u 0) := by
  let n:=force m u i-force m u 0-r • (u i-u 0)
  have y (j : Label) : (u j-u 0) ⬝ᵥ n=0 := by
    rw [dotProduct_comm]
    unfold n
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    exact sub_eq_zero.mpr (p i j)
  apply sub_eq_zero.mp
  apply dot_eq_zero
  change (force m u i-force m u 0-r • (u i-u 0)) ⬝ᵥ n=0
  rw [sub_dotProduct,sub_dotProduct,normal y,normal y,smul_dotProduct,y,
    smul_zero,sub_zero,sub_zero]

def Proportional (m : Label → ℝ) (u : Row Label ℝ) :=
  ∀ i j, relative m u i j*edge u 1 0=relative m u 1 1*inner u i j

lemma gravity (G : ℝ) (m : Label → ℝ) (u : Row Label ℝ) (i : Label) :
    force (fun k=>G*m k) u i=G • force m u i := by
  simp only [force,Finset.smul_sum,smul_smul,mul_assoc]

theorem projected (g : 0<G) (d : Four.Apart u) :
    Beam.Independent (fun i=>G*m i) u ↔ ¬Proportional m u := by
  unfold Beam.Independent
  apply not_congr
  constructor
  · rintro ⟨a,b⟩
    have v (i j : Label) : G * relative m u i j=a*inner u i j := by
      have c:=b 0 i
      rw [gravity,gravity,←smul_sub] at c
      unfold relative inner
      rw [←smul_eq_mul,←smul_dotProduct,c,smul_dotProduct,smul_eq_mul]
    intro i j
    apply mul_left_cancel₀ g.ne'
    rw [←mul_assoc,v,←mul_assoc,v]
    change a*inner u i j*inner u 1 1=a*inner u 1 1*inner u i j
    ring
  intro p
  let a:=relative m u 1 1/edge u 1 0
  have k : edge u 1 0≠0 := (dot_pos (sub_ne_zero.mpr (d 1 0 (by decide)))).ne'
  have w (i j : Label) : relative m u i j=a*inner u i j := by
    rw [show a=relative m u 1 1/edge u 1 0 from rfl,div_mul_eq_mul_div,eq_div_iff k]
    exact p i j
  refine ⟨G*a,fun i j=>?_⟩
  rw [gravity,gravity,←smul_sub,
    show force m u j-force m u i=force m u j-force m u 0-(force m u i-force m u 0) by abel,
    separate w j,separate w i,←smul_sub,smul_smul,sub_sub_sub_cancel_right]

end

end Survey
