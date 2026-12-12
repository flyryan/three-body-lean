module

public import ThreeBody.PhysicalLaunch
public import ThreeBody.DiskHomeo

/-! # The equal-mass shape coordinates are physical Jacobi coordinates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

open Shapes
namespace Uniform

/-- The normalization used in the shape proof. -/
def reference : Masses := Outer.bodies (m := 1) (G := 1/Real.sqrt 2) one_pos (by positivity)
def basis : Gaps := Outer.gaps (m := 1) (G := 1/Real.sqrt 2) one_pos (by positivity)

lemma represents : reference.Represents basis :=
  Outer.represents _ _

lemma values :
    basis.frame.c = ![1,1,1/2] ∧
    basis.frame.z = ![-Real.sqrt 3,Real.sqrt 3,0] := by
  have hA : basis.A = basis.a := Outer.A _ _
  have hB : basis.B = basis.A := rfl
  have hb : basis.b = basis.a := rfl
  have hd : basis.d^2 = 1/3 := by
    simpa only [basis,show (1:ℝ)+2 = 3 by norm_num] using
      Outer.d (m := 1) (G := 1/Real.sqrt 2) one_pos (by positivity)
  have hp := basis.dpos
  have hi : 1/basis.d = Real.sqrt 3 := by
    rw [←Real.sqrt_sq (by positivity : (0:ℝ) ≤ 1/basis.d),div_pow,hd]
    norm_num
  constructor
  · simp only [basis,Gaps.frame,Outer.gaps]
    funext i
    fin_cases i <;> norm_num <;> field_simp
    ring
  simp only [Gaps.frame,Gaps.l,Gaps.j,hB,hA,hb,←hi]
  have ha := basis.ha
  funext i
  fin_cases i <;> norm_num <;> field_simp
  norm_num

theorem potential (x y : E) : basis.frame.V x y = equal.V x y := by
  unfold Euler.V
  rw [values.1,values.2]
  norm_num [equal,Euler.symmetric,Fin.sum_univ_succ]
  ring

theorem forces (x y : E) : basis.frame.force x y = equal.force x y := by
  simp only [Euler.force,Euler.lam,Euler.sep,values.1,values.2]
  norm_num [equal,Euler.symmetric,Fin.sum_univ_succ]
  exact ⟨add_left_comm _ _ _,add_comm _ _,add_comm _ _⟩

theorem project_accel (Q : Bodies E) :
    basis.project (reference.accel Q) =
      (-(equal.force (basis.project Q).1 (basis.project Q).2).X
        (basis.project Q).1 (basis.project Q).2,
       -(equal.force (basis.project Q).1 (basis.project Q).2).Y
        (basis.project Q).1 (basis.project Q).2) := by
  rw [reference.project_accel represents,forces]

theorem energy (Q V : Bodies E) :
    reference.energyOf Q V = launchEnergy equal (basis.project Q).1 (basis.project Q).2
      (basis.project V) := by
  rw [reference.energy_eq represents,launchEnergy,potential]
  rfl

end Uniform

end ThreeBody
