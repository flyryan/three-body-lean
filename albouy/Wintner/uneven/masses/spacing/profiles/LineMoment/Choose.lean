module

public import LineMoment.Construct

@[expose] public section
noncomputable section
namespace LineMoment
open Four Tilt Horizon Beam Strait Firth Set Filter Topology
open scoped Matrix Classical
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ G μ : ℝ}
open EqualStep LineCensus

/-- An explicit transverse displacement makes every real shear attainable
when the limiting velocities reverse. -/
theorem choose (d : Straight u) (e : Apart u) (h : Echoes u) (β : ℝ) :
    ∃ b,Slope u b β ∧ Echoes b ∧ Wide u b := by
  obtain ⟨x,y,z,k,o⟩:=d.choose
  let X := axis u 0 x
  let T : Label → ℝ := ![0,1,0,1]
  let b : Row Label ℝ := fun i=>T i • (β • x + y) + X i • z
  have x0 : X 0=0 := by simp [X,axis]
  have b0 : b 0=0 := by simp [b,x0,T]
  have xe : X 3=X 1+X 2 := by
    unfold X axis
    rw [show u 3-u 0=_ from h,add_dotProduct]
  have ax : axis b 0 z=X := by
    funext i
    rw [axis,b0,sub_zero]
    simp only [b,add_dotProduct,smul_dotProduct,o.nn,o.ez,o.fz,smul_eq_mul]
    ring
  have ay : axis b 0 y=T := by
    funext i
    rw [axis,b0,sub_zero]
    simp only [b,add_dotProduct,smul_dotProduct,o.fn,o.ef,o.nf,smul_eq_mul]
    ring
  have az : axis b 0 x=β • T := by
    funext i
    rw [axis,b0,sub_zero]
    simp only [b,add_dotProduct,smul_dotProduct,o.en,o.fe,o.ne,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨b,⟨0,x,y,z,0,1,k,o,one_pos,?_,?_⟩,?_,?_⟩
  · rw [one_smul];exact ax
  · rw [ay,az]
    intro i j
    simp only [Pi.smul_apply,smul_eq_mul];ring
  · rw [Echoes,b0,sub_zero,sub_zero,sub_zero]
    simp [b,xe,T,add_smul,add_assoc]
  intro n f g
  have tn : T 2=0 := rfl
  have tt : T 1=1 := rfl
  have a : u 2-u 0=X 2 • x := by
    rw [k]
    simp [X,axis,Beam.angle,sub_dotProduct]
  have t : X 2 ≠ 0 := by
    intro r
    rw [r,zero_smul] at a
    exact e 2 0 (by decide) (sub_eq_zero.mp a)
  have xf := f 2 0
  rw [a,smul_dotProduct,smul_eq_mul] at xf
  have xn := (mul_eq_zero.mp xf).resolve_left t
  have zf:=g 2 0
  rw [b0,sub_zero,show b 2 = _ + _ from rfl,tn,zero_smul,zero_add,smul_dotProduct,smul_eq_mul] at zf
  have zn := (mul_eq_zero.mp zf).resolve_left t
  have yn:=g 1 0
  rw [b0,sub_zero,show b 1 = _ + _ from rfl,tt,one_smul,add_dotProduct,smul_dotProduct,
    zn,smul_zero,add_zero,add_dotProduct,smul_dotProduct,xn,smul_zero,zero_add] at yn
  rw [o.resolve n,dotProduct_comm n x,dotProduct_comm n y,dotProduct_comm n z,xn,yn,zn]
  simp

end LineMoment
