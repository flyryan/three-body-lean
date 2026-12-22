import PhaseSpinSlope

/-! A variation fixing the velocity parameter and position field fixes both physical rates. -/
namespace Three.PhaseSpin
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic PhaseCircle LineChart LinePolynomial Polynomial PhaseField
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z a r p q U V ω : E}


omit [CharZero E] in
theorem keep_sum (l : Law D) (h : D p=0) (i : D q=0) : D (p+q)=0 := by
  rw [l.add,h,i,zero_add]

theorem keep (m : Orbit F x y u v d α β γ P Q) (i : I^2= -1) (k : F I=0)
    (n : u^2+v^2≠0) (l : Law D) (h : ∀ a : base F x y,D ((base F x y).subtype a)=0)
    (a : D (vel I u v)=0) : D u=0 ∧ D v=0 := by
  have z : D (PhaseCircle.size u v)=0:=h ⟨_,size_mem m⟩
  rw [←pair i,prodD l,a,zero_mul] at z
  have g : D (bar I u v)=0:=by
    apply (mul_eq_zero.mp _).resolve_left (speeds i n).1
    simpa using z
  have b:=keep_sum l a g
  rw [PhaseCircle.first] at b
  have w : D I=0:=h ⟨_,constant x y k⟩
  refine ⟨b,?_⟩
  have y : D (I*(bar I u v-vel I u v))=0:=by
    rw [prodD l,l.sub,g,a,w];ring
  rwa [PhaseCircle.second i] at y

end
end Three.PhaseSpin
