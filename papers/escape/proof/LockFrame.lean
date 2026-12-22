import OpenTestFinal

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Orthogonal coordinates on the limiting triangle. Norms of the
axes are equal, with no unit-speed or orientation hypothesis. -/

def weld (x y : V ℝ) : Point := Sum.elim x y

lemma weld_x (x y : V ℝ) : edgeAt (weld x y) .x=x := funext (at_x _)
lemma weld_y (x y : V ℝ) : edgeAt (weld x y) .y=y := funext (at_y _)

lemma edge_ext (u : edgeAt b .x=edgeAt q .x) (w : edgeAt b .y=edgeAt q .y) : b=q := by
  funext i
  cases i with
  | inl j => simpa only [at_x] using congrFun u j
  | inr j => simpa only [at_y] using congrFun w j

structure Axes (v : Point) where
  window : OpenBarrier.Window v
  A : V ℝ
  H : V ℝ
  L : ℝ
  h : ℝ
  pos : 0<L
  slope : 0<h
  long : A ⋆₃ A=L
  high : H ⋆₃ H=L
  perp : A ⋆₃ H=0
  fst : edgeAt v .x=A+h • H
  snd : edgeAt v .y=A-h • H

lemma axes (w : OpenBarrier.Window v) (k : OpenReading.balance v=0) :
    Nonempty (Axes v) := by
  let a := edgeAt v .x
  let b := edgeAt v .y
  let A := (2:ℝ)⁻¹ • (a+b)
  let B := (2:ℝ)⁻¹ • (a-b)
  have n : a+b≠0 := by
    have j:=velocity_edges w.area .z
    rw [at_z] at j
    exact j
  have q : a-b≠0 := by
    intro i
    have f:=w.area
    change a ×₃ b≠0 at f
    exact f (by rw [sub_eq_zero.mp i,cross_self])
  have m : 0<A ⋆₃ A :=
    (RealPhase.sq_nonneg _).lt_of_ne (self_ne (smul_ne_zero (by norm_num : (2:ℝ)⁻¹≠0) n)).symm
  have t : 0<B ⋆₃ B :=
    (RealPhase.sq_nonneg _).lt_of_ne (self_ne (smul_ne_zero (by norm_num : (2:ℝ)⁻¹≠0) q)).symm
  let h:=Real.sqrt (B ⋆₃ B/(A ⋆₃ A))
  have r:=div_pos t m
  have u : 0<h:=Real.sqrt_pos.mpr r
  have j : h^2=B ⋆₃ B/(A ⋆₃ A):=Real.sq_sqrt r.le
  refine ⟨w,A,h⁻¹ • B,A ⋆₃ A,h,m,u,rfl,?_,?_,?_,?_⟩
  · rw [mul_dot,dot_mul,←mul_assoc,←sq,inv_pow,j]
    field_simp
  · change a ⋆₃ a-b ⋆₃ b=0 at k
    simp only [A,B,dot_mul,mul_dot,add_dot,dot_sub,dot_comm b a,sub_eq_zero.mp k]
    ring
  · rw [smul_smul,mul_inv_cancel₀ u.ne',one_smul]
    change a=A+B
    ext i
    simp only [A,B,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  · rw [smul_smul,mul_inv_cancel₀ u.ne',one_smul]
    change b=A-B
    ext i
    simp only [A,B,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring

namespace Axes

variable (R : Axes v)

def xy (a b : ℝ) := a • R.A + b • R.H
def dens := 1+R.h^2

lemma posD : 0<R.dens := by unfold dens; positivity

lemma flip : R.H ⋆₃ R.A=0 := by rw [dot_comm,R.perp]

lemma inner (a b c d : ℝ) :
    R.xy a b ⋆₃ R.xy c d=R.L*(a*c+b*d) := by
  simp only [xy,add_dot,dot_add,mul_dot,dot_mul,R.long,R.high,R.perp,R.flip]
  ring

lemma first : edgeAt v .x=R.xy 1 R.h := by rw [xy,one_smul,R.fst]
lemma second : edgeAt v .y=R.xy 1 (-R.h) := by rw [xy,one_smul,R.snd,neg_smul,sub_eq_add_neg]

lemma third : edgeAt v .z=R.xy 2 0 := by
  rw [at_z,R.fst,R.snd,xy,zero_smul,add_zero,two_smul]
  abel

lemma speedX : speed v .x=R.L*R.dens := by
  rw [speed,norm2,R.first,R.inner,dens];ring
lemma speedY : speed v .y=R.L*R.dens := by
  rw [speed,norm2,R.second,R.inner,dens];ring
lemma speedZ : speed v .z=4*R.L := by rw [speed,norm2,R.third,R.inner];ring

end Axes

end
end Three.Locked
