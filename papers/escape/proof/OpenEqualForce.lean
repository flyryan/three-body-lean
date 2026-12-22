import OpenCrossFinal

/-! The transverse factor and the common longitudinal term in the Newtonian offset. -/
namespace Three.OpenEqual
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenBarrier OpenReading OpenRadial
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


def spread (v : Point) (δ : ℝ) := δ*(invCube v .x-invCube v .z)

def drift (m : Data) (v : Point) (δ : ℝ) :=
  -δ*(m.m₁+m.m₂+m.m₃)*invCube v .x

lemma weights (h : balance v = 0) : invCube v .y = invCube v .x := by
  have c : speed v .y = speed v .x := (sub_eq_zero.mp h).symm
  change (Real.sqrt (speed v .y))⁻¹ ^ 3 = (Real.sqrt (speed v .x))⁻¹ ^ 3
  rw [c]

lemma gap_ne (w : Window v) (d : δ≠0) : spread v δ ≠ 0 := by
  refine mul_ne_zero d (sub_ne_zero.mpr fun e => w.first ?_)
  have n := inv_injective ((show Odd 3 by decide).pow_injective e)
  change RealPhase.dist v .x=RealPhase.dist v .z at n
  rw [speed_sq,speed_sq,n]

lemma left (m : Data) (δ : ℝ) (h : balance v = 0) :
    edgeAt (offset m v δ) .x =
    drift m v δ • edgeAt v .x + (m.m₃*spread v δ) • edgeAt v .z := by
  rw [offset,PathForce.edge_smul,field_left,weights h,at_z]
  funext k
  simp only [drift,spread,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma right (m : Data) (δ : ℝ) (h : balance v = 0) :
    edgeAt (offset m v δ) .y =
    drift m v δ • edgeAt v .y + (m.m₁*spread v δ) • edgeAt v .z := by
  rw [offset,PathForce.edge_smul,field_right,weights h,at_z]
  funext k
  simp only [drift,spread,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma third (m : Data) (δ : ℝ) (h : balance v = 0) :
    edgeAt (offset m v δ) .z =
    (drift m v δ + (m.m₁+m.m₃)*spread v δ) • edgeAt v .z := by
  rw [at_z,left m δ h,right m δ h,at_z]
  funext k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.OpenEqual
