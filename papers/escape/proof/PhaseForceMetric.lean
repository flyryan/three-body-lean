import PhaseBaseFinal

/-! The metric test also excludes identically isotropic physical rates. -/
namespace Three.PhaseForce
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {I z a r : E}


theorem kinetic (m : TurnShape.State F x y u v d α β γ P Q)
    (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0) : u^2+v^2≠0 := by
  let D:=clock F x (y/x) (area x y u v) (d/x) γ
  have k (z) (q : F z=0) : D z=0:=by simp only [D,clock,q,mul_zero]
  have a : D (P/α)=0:=k _ (by rw [quotient m.law m.a,m.px,m.ax,zero_div,
    mul_zero,zero_div,sub_zero])
  have b : D (γ^2*Q/α)=0:=k _ (by
    rw [quotient m.law m.a,prodD m.law,powerD m.law,m.gx,m.qx,m.ax]
    ring)
  have h : D (energy x y u v d α β P Q/α)=0:=k _ (by
    rw [quotient m.law m.a,conserved m.toOrbit,m.ax,zero_div,mul_zero,zero_div,sub_zero])
  have g:=m.unit
  have z:=equations m
  rw [r] at z g
  obtain ⟨j,_,_⟩:=TurnGalois.bounds c p g
  have nb:=TurnMetric.nonzero ((map_ne_zero c).mpr p.ne') m.g j
    (k _ (f e)) (k _ m.gx) a b h z
  apply right_ne_zero_of_mul (a:=(d/x)^4)
  rw [metric_value m]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ m.moving)
    (pow_ne_zero _ (inv_ne_zero m.nx))) nb

end
end Three.PhaseForce
