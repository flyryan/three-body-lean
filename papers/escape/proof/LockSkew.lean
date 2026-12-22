import LockFrame

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Perturbations in the plane which are odd under exchanging
the two endpoints and reflecting the second coordinate. -/

namespace Axes

variable (R : Axes v)

def cut (p q : ℝ) : Point :=
  weld (R.xy (p-R.h*q) (R.h*p+q)) (R.xy (-(p-R.h*q)) (R.h*p+q))

lemma cutX (p q : ℝ) :
    edgeAt (R.cut p q) .x=R.xy (p-R.h*q) (R.h*p+q) := weld_x _ _

lemma cutY (p q : ℝ) :
    edgeAt (R.cut p q) .y=R.xy (-(p-R.h*q)) (R.h*p+q) := weld_y _ _

lemma cutZ (p q : ℝ) : edgeAt (R.cut p q) .z=R.xy 0 (2*(R.h*p+q)) := by
  rw [at_z,R.cutX,R.cutY]
  ext i
  simp only [xy,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def alpha (b : Point) := (R.A ⋆₃ edgeAt b .x - R.A ⋆₃ edgeAt b .y)/(2*R.L)
def beta (b : Point) := (R.H ⋆₃ edgeAt b .x + R.H ⋆₃ edgeAt b .y)/(2*R.L)
def along (b : Point) := (R.alpha b + R.h * R.beta b)/R.dens
def across (b : Point) := (R.beta b - R.h * R.alpha b)/R.dens

lemma solveA (b : Point) : R.along b - R.h*R.across b = R.alpha b := by
  have d:=R.posD.ne'
  unfold along across
  field_simp
  unfold dens
  ring

lemma solveH (b : Point) : R.h*R.along b + R.across b = R.beta b := by
  have d:=R.posD.ne'
  unfold along across
  field_simp
  unfold dens
  ring

lemma identify (b : Point) :
    R.cut (R.along b) (R.across b)=
    weld (R.xy (R.alpha b) (R.beta b)) (R.xy (-R.alpha b) (R.beta b)) := by
  rw [cut,R.solveA,R.solveH]

lemma vanishing (b : Point) (f : R.along b=0) (g : R.across b=0) :
    SampleWindow.difference v b=0 ∧
    edgeAt v .x ⋆₃ edgeAt b .y = edgeAt v .y ⋆₃ edgeAt b .x := by
  have a:=R.solveA b
  have c:=R.solveH b
  rw [f,g,mul_zero,sub_zero,alpha] at a
  rw [f,g,mul_zero,zero_add,beta] at c
  have n:=mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) R.pos.ne'
  have A:=(div_eq_zero_iff.mp a.symm).resolve_right n
  have H:=(div_eq_zero_iff.mp c.symm).resolve_right n
  simp only [SampleWindow.difference,cov,R.fst,R.snd,add_dot,sub_dot,mul_dot]
  constructor
  · linear_combination A + R.h*H
  · linear_combination -A + R.h*H

def firstDual (m : Data) := 1/m.m₁ + 2/(m.m₂*R.dens)
def secondDual (m : Data) := -2*R.h/(m.m₂*R.dens)

lemma first_ok (m : Data) : 0<R.firstDual m := by
  have a:=m.h₁
  have b:=m.h₂
  have c:=R.posD
  unfold firstDual
  positivity

lemma second_ok (m : Data) : R.secondDual m≠0 := by
  have a:=m.h₂
  have b:=R.posD
  have c:=R.slope
  unfold secondDual
  exact div_ne_zero (mul_ne_zero (by norm_num) c.ne') (mul_ne_zero a.ne' b.ne')

def test (m : Data) := R.cut (R.firstDual m) (R.secondDual m)

lemma testX (m : Data) :
    edgeAt (R.test m) .x=m.m₁⁻¹ • edgeAt v .x + m.m₂⁻¹ • edgeAt v .z := by
  have a:=m.h₁
  have b:=m.h₂
  have c:=R.posD
  rw [test,R.cutX,R.first,R.third]
  ext i
  simp only [firstDual,secondDual,xy,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  field_simp
  unfold dens
  ring

lemma testY (m : Data) :
    edgeAt (R.test m) .y= -(m.m₁⁻¹ • edgeAt v .y + m.m₂⁻¹ • edgeAt v .z) := by
  have a:=m.h₁
  have b:=m.h₂
  have c:=R.posD
  rw [test,R.cutY,R.second,R.third]
  ext i
  simp only [firstDual,secondDual,xy,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
  field_simp
  unfold dens
  ring

lemma testZ (m : Data) :
    edgeAt (R.test m) .z=m.m₁⁻¹ • (edgeAt v .x-edgeAt v .y) := by
  rw [at_z,R.testX,R.testY,smul_sub]
  abel

end Axes

end
end Three.Locked
