import PhaseShapeBalance

/-! One spinning axis and a nonzero force on the other preclude a constant shape. -/
namespace Three.PhaseShape
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}


theorem changing (m : Orbit F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (l : P=0 → F u≠0) (r : Q=0 → F v≠0) :
    area x y u v≠0 := by
  intro h
  obtain ⟨a,b⟩:=stationary m t h
  rw [m.left] at a
  rw [m.right] at b
  rcases t with ⟨_,q⟩|⟨p,_⟩
  · exact r q (by rw [b,m.law.zero])
  · exact l p (by rw [a,m.law.zero])

end
end Three.PhaseShape
