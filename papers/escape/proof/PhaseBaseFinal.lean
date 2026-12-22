import PhaseBasePartial

/-! The time derivative and the dilation give a pair of normalized position derivatives. -/
namespace Three.PhaseBase
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape LinePolynomial LineChart Polynomial
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {z a r : E}


omit [CharZero E] in
theorem build (m : Orbit F x y u v d α β γ P Q)
    (n : area x y u v≠0) (l : Law W) (k : ∀ a,F a=0 → W a=0) (a : W x=x) (b : W y=y) :
    ∃ D Z, Basis F x y u v D Z := by
  let j:=area x y u v
  have h : j≠0:=n
  refine ⟨_,_,⟨((l.scale v).minus (m.law.scale y)).scale j⁻¹,
    ((m.law.scale x).minus (l.scale u)).scale j⁻¹,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro t z;rw [k _ z,z];ring
  · intro t z;rw [k _ z,z];ring
  · rw [a,m.left,mul_comm v]
    exact inv_mul_cancel₀ h
  · rw [b,m.right];ring
  · rw [a,m.left];ring
  · rw [b,m.right,mul_comm u]
    exact inv_mul_cancel₀ h
  intro t
  field_simp
  dsimp [j,area]
  ring

theorem positions (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0) :
    ∃ D Z, Basis F x y u v D Z := by
  obtain ⟨W,l,k,a,b⟩:=TurnRadial.dilation m t p r f
  exact build m.toOrbit m.moving l k a b

end
end Three.PhaseBase
