import PhasePairFinal

/-! One vector with radial acceleration, its scalar length and its conserved angular momentum. -/
namespace Three.PhaseAxis
noncomputable section
open ZPlane LogPole LinePole IsoRatio 
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}


def spin (X U : V E) := (X ×₃ U) ⋆₃ (X ×₃ U)

structure Axis (F : E → E) (X U : V E) (x u s : E) : Prop where
  law : Law F
  nx : x≠0
  length : X ⋆₃ X=x^2
  step : F ∘ X=U
  force : F ∘ U=s • X
  speed : F x=u

variable (m : Axis F X U x u s)
include m

omit [CharZero E] in
theorem Axis.cross : F ∘ (X ×₃ U)=0 := by
  rw [dif_cross m.law,m.step,m.force,cross_scaled,cross_self,cross_self,
    smul_zero,add_zero]

omit [CharZero E] in
theorem Axis.constant : F (spin X U)=0 := by
  rw [spin,dif_sq m.law,m.cross,dot_zero,mul_zero]

theorem Axis.along : X ⋆₃ U=x*u := by
  have h:=congrArg F m.length
  rw [dif_sq m.law,m.step,powerD m.law,m.speed] at h
  norm_num at h
  linear_combination h/2

theorem Axis.energy : spin X U=x^2*(U ⋆₃ U-u^2) := by
  rw [spin,cross_sq,m.length,m.along]
  ring

theorem Axis.acceleration : F u=s*x+spin X U/x^3 := by
  have h:=congrArg F m.along
  rw [dif_dot m.law,m.step,m.force,dot_mul,m.length,prodD m.law,m.speed] at h
  rw [m.energy]
  field_simp [m.nx]
  linear_combination -h

end
end Three.PhaseAxis
