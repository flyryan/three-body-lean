import PhaseSpinKeep

/-! A rotating phase with nonzero position-dependent rate is free over the reduced variables. -/
namespace Three.PhaseSpin
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic PhaseCircle LineChart LinePolynomial Polynomial PhaseField
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z a r p q U V ω : E}


theorem vary [IsAlgClosed E] (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0)
    (i : I^2= -1) (k : F I=0) (a : ω∈base F x y) (g : ω≠0) (n : z≠0)
    (h : F z=ω*z) :
    ∃ W, Law W ∧ (∀ y,F y=0 → W y=0) ∧ W x=0 ∧ W y=0 ∧
      W u=0 ∧ W v=0 ∧ W z=1 := by
  let A:=base F x y
  have : IsAlgClosed A:=PhaseBase.closed F x y
  have h₀:=m.unit
  rw [r] at h₀
  have v₀:=(TurnRadial.changing m.toOrbit m.a p r h₀ f t m.moving).2
  have y₀:=PhaseForce.kinetic m p r f
  obtain ⟨D,Z,b⟩:=positions m t p r f
  obtain ⟨j,l⟩:=PhaseCircle.chart m.toOrbit b i k y₀ v₀
  have u₀:=transverse m t p r f b i k l.par
  let α : A:=⟨_,a⟩
  have t₀ : α≠0:=(map_ne_zero A.subtype).mp g
  have c₀ : vel I u v*F z=A.subtype α*vel I u v*z:=by
    change vel I u v*F z=ω*vel I u v*z
    rw [h]
    ring
  obtain ⟨W,w,o,x₁,g₁⟩:=PhaseTest.vary l u₀ t₀ n c₀
  obtain ⟨a₁,b₁⟩:=keep m.toOrbit i k y₀ w o x₁
  exact ⟨W,w,fun r t=>o ⟨r,constant x y t⟩,o ⟨_,PhaseBase.left F x y⟩,
    o ⟨_,PhaseBase.right F x y⟩,a₁,b₁,g₁⟩

end
end Three.PhaseSpin
