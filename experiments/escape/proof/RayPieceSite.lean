import PoleEquationsFinal

/-! A single forward edge parallel to a unit direction. -/
namespace Three.RayPiece
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology 
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} 

structure Site (e : V ℝ) (d T : ℝ) (v q : Point) (i : Edge) : Prop where
  unit : e ⋆₃ e = 1
  gap : 0<d
  ahead : 0<T
  move : edgeAt v i = d • e
  place : edgeAt q i = T • edgeAt v i

lemma Site.speed2 (u : Site e d T v q i) : speed v i=d^2 := by
  change edgeAt v i ⋆₃ edgeAt v i = _
  rw [u.move,mul_dot,dot_mul,u.unit]
  ring

lemma Site.length (u : Site e d T v q i) : RealPhase.dist v i=d := by
  have h:=u.speed2
  rw [speed_sq] at h
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) u.gap.le).mp h

lemma Site.long (u : Site e d T v q i) : center v q i=T := by
  unfold center cov
  rw [u.place,dot_mul,u.move,mul_dot,dot_mul,u.unit,u.speed2]
  have h:=u.gap
  field_simp

lemma Site.radius (u : Site e d T v q i) : size v q i=T := by
  have m : speed q i=(T*d)^2 := by
    change edgeAt q i ⋆₃ edgeAt q i = _
    rw [u.place,u.move,mul_dot,dot_mul,mul_dot,dot_mul,u.unit]
    ring
  rw [speed_sq] at m
  have h : RealPhase.dist q i = T*d := (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_pos u.ahead u.gap).le).mp m
  rw [size,u.length,h]
  exact mul_div_cancel_right₀ _ u.gap.ne'

end
end Three.RayPiece
