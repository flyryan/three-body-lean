import PhaseTangentScale

/-! Vanishing torque cannot be an identity in two free positions with exactly one rotating axis. -/
namespace Three.PhaseTangent
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic PhaseCircle
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {I z a r p q U V : E}


theorem torque (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0) :
    x*F v-y*F u≠0 := by
  obtain ⟨W,l,k,a,b⟩:=TurnRadial.dilation m t p r f
  intro q
  have z:=congrArg W q
  rw [l.sub,prodD l,prodD l,a,b,l.zero] at z
  have h : x*(Q/y^3)=y*(P/x^3):=by
    linear_combination x*second m.toOrbit l k a b - y*first m.toOrbit l k a b - z - q
  rcases t with ⟨n,q⟩|⟨q,n⟩
  · rw [q,zero_div,mul_zero] at h
    exact mul_ne_zero m.ny (div_ne_zero n (pow_ne_zero _ m.nx)) h.symm
  rw [q,zero_div,mul_zero] at h
  exact mul_ne_zero m.nx (div_ne_zero n (pow_ne_zero _ m.ny)) h

theorem moving (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0)
    (l : Law D) (a : D x=U) (b : D y=V) (s : D U=F u) (w : D V=F v) :
    area x y U V≠0 := by
  intro bad
  have v:=congrArg D bad
  rw [area,l.sub,prodD l,prodD l,a,b,s,w,l.zero] at v
  exact torque m t p r f (by linear_combination v)

end
end Three.PhaseTangent
