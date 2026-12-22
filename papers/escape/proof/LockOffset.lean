import LockSkew

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! On the outgoing line both speeds and the widths in absolute
value match. The third edge is radial. -/

namespace Axes
variable (R : Axes v)

def base (z k : ℝ) : Point :=
  weld (R.xy (z-R.h*k) (R.h*z+k)) (R.xy (z-R.h*k) (-(R.h*z+k)))

lemma baseX (z k : ℝ) :
    edgeAt (R.base z k) .x=R.xy (z-R.h*k) (R.h*z+k) := weld_x _ _
lemma baseY (z k : ℝ) :
    edgeAt (R.base z k) .y=R.xy (z-R.h*k) (-(R.h*z+k)) := weld_y _ _
lemma baseZ (z k : ℝ) :
    edgeAt (R.base z k) .z=R.xy (2*(z-R.h*k)) 0 := by
  rw [at_z,R.baseX,R.baseY]
  ext i
  simp only [xy,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

include R in
lemma tied : invCube v .y=invCube v .x := by
  have e:=R.speedY.trans R.speedX.symm
  exact congrArg (fun t:ℝ=>(Real.sqrt t)⁻¹^3) e
include R in
lemma distinct : invCube v .x≠invCube v .z := by
  intro p
  apply R.window.first
  have t:=inv_injective ((show Odd 3 by decide).pow_injective p)
  rw [speed_sq,speed_sq,t]

def width (m : Data) (δ : ℝ) :=
  -2*m.m₁*δ*R.h*(invCube v .x-invCube v .z)/R.dens

def origin (m : Data) (δ : ℝ) :=
  R.h*R.width m δ - δ*(m.m₂*invCube v .x+2*m.m₁*invCube v .z)

lemma nz (m : Data) (u : 0<δ) : R.width m δ≠0 := by
  unfold width
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) m.h₁.ne') u.ne') R.slope.ne') (sub_ne_zero.mpr R.distinct))
    R.posD.ne'

lemma shift (m : Data) (δ : ℝ) :
    R.h * R.origin m δ + R.width m δ = -δ * R.h * ((2*m.m₁+m.m₂)*invCube v .x) := by
  have u:=R.posD.ne'
  unfold origin width
  field_simp
  unfold dens
  ring

lemma ray (eq : m.m₁=m.m₃) (s δ : ℝ) :
    ExitLine.line s v (offset m v δ) = R.base (s+R.origin m δ) (R.width m δ) := by
  have t : s+R.origin m δ-R.h*R.width m δ =
      s-δ*(m.m₂*invCube v .x+2*m.m₁*invCube v .z) := by unfold origin; ring
  have u : R.h*(s+R.origin m δ)+R.width m δ =
      R.h*s-δ*R.h*((2*m.m₁+m.m₂)*invCube v .x) := by linear_combination R.shift m δ
  apply edge_ext
  · rw [R.baseX,t,u]
    simp only [ExitLine.line,offset,PathForce.edge_add,PathForce.edge_smul,field_left,←eq,
      R.first,R.second,R.third,R.tied]
    ext i
    simp only [xy,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · rw [R.baseY,t,u]
    simp only [ExitLine.line,offset,PathForce.edge_add,PathForce.edge_smul,field_right,←eq,
      R.first,R.second,R.third,R.tied]
    ext i
    simp only [xy,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

lemma aheadZ {z k : ℝ} (e : Ahead v (R.base z k)) : 0<z-R.h*k := by
  have t:=e .z
  rw [center,cov,R.baseZ,R.third,R.inner,R.speedZ] at t
  have g:=R.pos
  convert t using 1
  field_simp
  ring

end Axes

end
end Three.Locked
