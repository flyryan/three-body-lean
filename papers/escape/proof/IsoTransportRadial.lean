import IsoTransportEliminate

/-! Radial contraction of the reduced Newtonian force. -/
namespace Three.IsoTransport
noncomputable section
open ZPlane LogPole LinePole IsoRatio IsoConic
variable {L : Type*} [Field L] [CharZero L] {F : L → L} {c : ℝ →+* L} {e : ℝ}
  {x y u v R α γ I k j T : L}


open IsoPositions

omit [CharZero L] in
theorem contraction (m : Motion c e F x y u v R α γ) :
    x*F u + y*F v = -potential α (c e) x R := by
  have a := (eq_div_iff (pow_ne_zero 2 m.nx)).mpr ((mul_comm _ _).trans m.first)
  have b := (eq_div_iff (pow_ne_zero 2 m.nx)).mpr ((mul_comm _ _).trans m.second)
  rw [a,b,IsoRatio.radial,potential]
  field_simp [m.nx,m.nr]
  linear_combination α*c e*distance m

theorem energy_pair (s : I^2= -1) (u v α e x R : L) :
    2*(energy α e x R u v/2-vel I u v*bar I u v) = -potential α e x R := by
  rw [energy,vel,bar,div_mul_div_comm,product s]
  ring

theorem physical (m : Motion c e F x y u v R α γ)
    (b : IsoConic.Cover I k j x y (x*R) T) (t : F I=0) :
    down I x y * (F (vel I u v) + A k j T * F (bar I u v)) =
      2*(energy α (c e) x R u v/2-vel I u v*bar I u v) := by
  rw [energy_pair b.sq,←contraction m,mul_add,←mul_assoc,←b.upper,vel,bar]
  unfold up down
  rw [quotient m.law (by norm_num : (2:L)≠0),quotient m.law (by norm_num : (2:L)≠0),
    m.law.add,m.law.sub,prodD m.law I v,t,LineWall.digit m.law]
  linear_combination -y*F v*b.sq

end
end Three.IsoTransport
