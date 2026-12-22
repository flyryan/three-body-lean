import IsoNullShape

/-! The physical acceleration never has identically vanishing squared length. -/
namespace Three.IsoNull
noncomputable section
open ZPlane LogPole LinePole IsoRatio Polynomial
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E} [CharZero E]


variable (m : Motion c e F x y u v R α γ)
include m

omit [CharZero E] in
theorem magnitude :
    (x^2*R^3)^2*((F u)^2+(F v)^2)=
    α^2*((R^3+c e)^2+(c e)^2*γ*(R^2-1)) := by
  have g : x^2*R^3*F u= -α*(R^3+c e) := by
    rw [mul_right_comm,m.first,radial]
    field_simp [m.nr]
    ring
  have h : x^2*R^3*F v= -α*c e*γ*(y/x) := by
    rw [mul_right_comm,m.second,div_mul_cancel₀ _ (pow_ne_zero 3 m.nr)]
  rw [mul_add,←mul_pow,←mul_pow,g,h,m.shape]
  ring

theorem acceleration (j : area x y u v≠0) : (F u)^2+(F v)^2≠0 := by
  apply right_ne_zero_of_mul (a:=(x^2*R^3)^2)
  rw [magnitude m]
  exact mul_ne_zero (pow_ne_zero 2 m.na) (force_polynomial m j)

theorem velocity (j : area x y u v≠0) : u^2+v^2≠0 := by
  intro k
  have p : v≠0 := by
    intro w
    have t : u=0 := by
      by_contra h
      exact pow_ne_zero 2 h (by simpa [w] using k)
    exact j (by rw [area,w,t,mul_zero,mul_zero,sub_zero])
  have g:=congrArg F k
  rw [m.law.add,powerD m.law,powerD m.law,m.law.zero] at g
  norm_num only [Nat.cast_ofNat,pow_one] at g
  have h : u*F u+v*F v=0 := by linear_combination g/2
  apply mul_ne_zero (pow_ne_zero 2 p) (acceleration m j)
  linear_combination (F u)^2*k + (v*F v-u*F u)*h

end
end Three.IsoNull
