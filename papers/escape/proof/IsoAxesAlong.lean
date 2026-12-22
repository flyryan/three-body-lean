import IsoPairFinal

/-! A motion along one nonvanishing axis gives a scalar equation for its fractional rate. -/
namespace Three.IsoAxes
noncomputable section
open ZPlane LogPole LinePole
variable {E : Type} [Field E] [CharZero E] {F W : E → E}
  {X U : V E} {a s x : E}


structure Axis (F : E → E) (X U : V E) (a s : E) : Prop where
  law : Law F
  norm : X ⋆₃ X ≠ 0
  line : U=a • X
  step : F ∘ X=U
  force : F ∘ U=s • X

variable (d : Axis F X U a s)
include d

omit [CharZero E] in
lemma Axis.ne : X≠0 := by
  intro b
  exact d.norm (by rw [b,zero_dot])

omit [CharZero E] in
lemma Axis.rate : F a=s-a^2 := by
  have h : (F a+a^2-s) • X=0 := by
    have u:=d.force
    rw [d.line,dif_smul d.law,d.step,d.line,smul_smul,←add_smul,←sq] at u
    rw [sub_smul,u,sub_self]
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right d.ne))

omit [CharZero E] in
lemma Axis.length : F (X ⋆₃ X)=2*a*(X ⋆₃ X) := by
  rw [dif_dot d.law,d.step,d.line,mul_dot,dot_mul]
  ring

lemma Axis.base (n : x≠0) (b : X ⋆₃ X=x^2) : F x=a*x := by
  have k:=d.length
  rw [b,powerD d.law] at k
  norm_num at k
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:E)≠0) n)
  linear_combination k

end
end Three.IsoAxes
