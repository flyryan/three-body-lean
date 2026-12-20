import LineTrialNext

/-! A remainder divisible by the third power gives both coefficients. -/
namespace Three.LineTrial
noncomputable section
open ZPlane LogPole LineValue LineTame LineBinary
variable {K E : Type*} [Field K] [Field E] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z L C Q U V : E} {d g j c q X Y : K}


theorem exact_read (u : Data P H z) (v : Value P L d) {R : E} (w : Value P R Y)
    (h : (L-P.i d)/z=P.i X+z*R) : Reading P H z L d X Y := by
  have k := u.quiet.small _ w.reg
  have b : Value P (P.i X+z*R) X := by simpa using (P.const X).add (u.vanish.mul w)
  have g : H (P.i X+z*R)=z*(R+H R) := by
    rw [u.law.add,u.fixed,zero_add,prodD u.law,u.hz,mul_add]
  refine ⟨v,h.symm ▸ b,?_,?_⟩
  · have t : L-P.i d=z*(P.i X+z*R) := by rw [←h,mul_div_cancel₀ _ u.nz]
    have e := congrArg H t
    rw [u.law.sub,u.fixed,sub_zero,prodD u.law,u.hz,←mul_add] at e
    rw [e,mul_div_cancel_left₀ _ u.nz]
    exact P.S.add_mem b.reg (u.stable _ b.reg)
  rw [h,coefficient,g,prodD u.law,u.hz,u.law.add]
  have j := u.quiet.small _ k.reg
  have n : Value P 3 3 := by simpa using P.nat 3
  have a := (w.add (n.mul k)).add ((two P).mul j)
  simp only [mul_zero,add_zero] at a
  convert a using 1
  rw [div_eq_iff u.nz]
  ring

theorem read_of_error (u : Data P H z) (v : Value P L d)
    (e : ∃ R ∈ P.S, L=P.i d+P.i X*z+P.i Y*z^2+z^3*R) :
    Reading P H z L d X Y := by
  obtain ⟨R,r,h⟩ := e
  have w : Value P (P.i Y+z*R) Y := by simpa using (P.const Y).add (small_product u.vanish r)
  apply exact_read u v w
  rw [div_eq_iff u.nz,h]
  ring

end
end Three.LineTrial
