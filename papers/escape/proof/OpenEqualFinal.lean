import OpenEqualImpact

/-! The two centers agree only for equal outer masses. -/
namespace Three.OpenEqual
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenBarrier OpenReading OpenRadial
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


lemma dot_equal (h : balance v = 0) :
    edgeAt v .x ⋆₃ edgeAt v .z = edgeAt v .y ⋆₃ edgeAt v .z := by
  rw [at_z,dot_add,dot_add,dot_comm (edgeAt v .y) (edgeAt v .x)]
  change edgeAt v .x ⋆₃ edgeAt v .x - edgeAt v .y ⋆₃ edgeAt v .y = 0 at h
  linarith only [h]

lemma nonzero (w : Window v) (h : balance v = 0) :
    edgeAt v .x ⋆₃ edgeAt v .z ≠ 0 := by
  intro k
  apply speed_ne w.apart .z
  change edgeAt v .z ⋆₃ edgeAt v .z = 0
  conv_lhs => lhs; rw [at_z]
  rw [add_dot,←dot_equal h,k,add_zero]

theorem distinct (w : Window v) (h : balance v = 0) (e : δ≠0) (b : m.m₁≠m.m₃) :
    center v (offset m v δ) .x ≠ center v (offset m v δ) .y := by
  intro c
  have n : speed v .x = speed v .y := sub_eq_zero.mp h
  rw [center,center,←n] at c
  have k := congrArg (fun z => z * speed v .x) c
  simp only [div_mul_cancel₀ _ (speed_ne w.apart .x),cov,left m δ h,right m δ h,dot_add,
    dot_mul,←dot_equal h] at k
  have d : edgeAt v .x ⋆₃ edgeAt v .x = edgeAt v .y ⋆₃ edgeAt v .y := n
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr b) (gap_ne w e)) (nonzero w h)
  rw [d] at k
  linear_combination -k

end
end Three.OpenEqual
