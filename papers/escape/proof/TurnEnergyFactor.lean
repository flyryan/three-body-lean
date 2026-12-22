import TurnEnergyRow

/-! Passing an interpolation identity from a polynomial to an associated prime. -/
namespace Three.TurnEnergy
noncomputable section
open TurnField TurnRead TurnProject TurnThree LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z Y : E → E} {d δ : FieldOf K → FieldOf K}
  {p q w : (FieldOf K)[X]} {x y A H L e f : E} {a b c : K}


theorem associate (t : Board φ ψ D Z δ d) (z : Z A=0) (u : Irreducible q)
    (l : Interp φ D Z A P Q R e f (ψ q)) (j : Prime p) (r : p∣q) :
    Interp φ D Z A P Q R e f (ψ p) := by
  obtain ⟨v,a⟩:=r
  have k:=(u.isUnit_or_isUnit a).resolve_left j.not_isUnit
  obtain ⟨b,g,rfl⟩:=Polynomial.isUnit_iff.mp k
  have x:=(map_ne_zero_iff _ t.other.inj).mpr u.ne_zero
  have y:=(map_ne_zero_iff _ t.other.inj).mpr (C_ne_zero.mpr g.ne_zero)
  have m:=TurnThree.closure (P:=P) (Q:=Q) (R:=R) (e:=e) (f:=f) t z
  have b:=m.divide x y l (m.coeff b g.ne_zero)
  rwa [a,map_mul,mul_div_cancel_right₀ _ y] at b

theorem whole (t : Board φ ψ D Z δ d) (z : Z A=0) (u : Irreducible w)
    (i : Value P (ratio Z (ψ w)) 0) (j : Value Q (ratio Z (ψ w)) 1) :
    EnergyTest φ ψ D Z A P Q Q w :=
  ⟨_,0,fun _ m _ b => associate t z u (only t.original.dx i j) m b⟩

end
end Three.TurnEnergy
