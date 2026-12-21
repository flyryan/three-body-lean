module

public import LineZero.Observer

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open LineSign LineJet LineBridge LinePencil
open LineSign.Pencil (atPoint)
variable {a b c d i j ρ ν : ℝ}


variable {D η δ τ : ℝ}

local notation "X₀" => (LinePencil.X a b)
local notation "T₀" => (LineBridge.T a b)
local notation "M₀" => (gravity (LineBridge.mass a b) X₀)

lemma rescale (e : LineBridge.Units m X Y a b D τ ν η δ) (W : Label→ℝ) :
    gravity m X W=(η/D^3) • M₀ W := by
  have r (i j : Label) : X j-X i=D*(X₀ j-X₀ i) := by
    rw [←sub_sub_sub_cancel_right _ _ (X 0),e.sites,e.sites,mul_sub]
  have v (i : Label) : accel m (baseEdges X) W i =
      η/D^3*accel (LineBridge.mass a b) (baseEdges X₀) W i:=by
    rw [accel,accel,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [baseEdges,r,abs_mul,abs_of_pos e.d,e.weights,mul_inv_rev,div_eq_mul_inv,mul_pow]
    ring
  funext i
  rw [gravity,act_entry,v,v,Pi.smul_apply,smul_eq_mul,gravity,act_entry,mul_sub]

lemma locations (e : LineBridge.Units m X Y a b D τ ν η δ) (j : X 0=0) : X=D • X₀ := by
  funext i
  simpa only [j,sub_zero,Pi.smul_apply,smul_eq_mul] using e.sites i

lemma ordinates (e : LineBridge.Units m X Y a b D τ ν η δ) (j : Y 0=0) (k : Y 1=0) :
    Y = (D*δ) • T₀ := by
  have w:=e.rates 1
  have ht : T₀ 1=0:=by simp [LineBridge.T,LinePencil.Y]
  rw [k,j,sub_zero,ht,mul_zero,add_zero,show X₀ 1=1 by rfl,mul_one] at w
  have z:τ=0:= (mul_eq_zero.mp w.symm).resolve_left e.d.ne'
  funext i
  simpa only [j,sub_zero,z,zero_mul,zero_add,Pi.smul_apply,smul_eq_mul,mul_assoc]
    using e.rates i

/-- The eigenvalue on the one-dimensional quotient is stable under any
choice of lift of the fourth direction. -/
lemma across (g : LineBridge.Site a b) (e : LineBridge.Units m X Y a b D τ ν η δ)
    (h : X 0=0) {r : ℝ} (z : gravity m X Z=r • X + (-k) • Z)
    (i : column a b Z .third ≠ 0) :
    k=η/D^3*atPoint a b Pencil.k := by
  rw [rescale e] at z
  have w:=congrArg (view a b .third) z
  have xe : view a b .third X=0:=by
    rw [locations e h,map_smul,show view a b .third X₀=0 from congrFun X_col .third,smul_zero]
  simp only [map_add,map_smul,third_col g,xe,smul_eq_mul,mul_zero,zero_add] at w
  apply mul_right_cancel₀ (show view a b .third Z≠0 from i)
  linear_combination w

end LineZero
