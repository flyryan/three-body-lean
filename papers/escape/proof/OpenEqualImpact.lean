import OpenEqualForce

/-! The equal speeds leave a radial third side and two nonradial sides. -/
namespace Three.OpenEqual
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenBarrier OpenReading OpenRadial
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


lemma flat_of_parallel (p : Apart v) (j : edgeAt q i=t • edgeAt v i) :
    impact v i q = 0 := by
  have h : center v q i=t := by
    rw [center,cov,j,dot_mul]
    exact mul_div_cancel_right₀ _ (speed_ne p i)
  rw [impact_apply,j,h,sub_self]

lemma oblique (w : Window v) (e : δ≠0) (a : torque m v i ≠ 0) :
    impact v i (offset m v δ) ≠ 0 := by
  intro h
  have u := congrArg (fun z => edgeAt v i ×₃ z) h
  simp only [impact_apply,cross_diff,cross_scaled,cross_self,smul_zero,sub_zero,cross_zero,
    offset,PathForce.edge_smul,relative_torque] at u
  exact smul_ne_zero e (smul_ne_zero a w.area) u

theorem shape (w : Window v) (h : balance v = 0) (e : δ≠0) (m : Data) :
    Shape v (offset m v δ) := by
  refine ⟨?_,flat_of_parallel w.apart (third m δ h)⟩
  have n : invCube v .x - invCube v .z ≠ 0 := by
    intro k
    exact gap_ne w e (by rw [spread,k,mul_zero])
  intro i f
  apply oblique w e
  cases i
  · rw [torque,weights h]
    exact mul_ne_zero m.h₃.ne' n
  · rw [torque]
    exact mul_ne_zero m.h₁.ne' (sub_ne_zero.mpr (sub_ne_zero.mp n).symm)
  exact (f rfl).elim

end
end Three.OpenEqual
