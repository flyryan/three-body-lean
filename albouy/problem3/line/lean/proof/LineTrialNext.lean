import LineTrialHigh

/-! Extract the next integer-order term without excluding fractional intermediate orders. -/
namespace Three.LineTrial
noncomputable section
open ZPlane LogPole LineValue LineTame LineBinary
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z L C Q U V : E} {d g j c q X Y : K}


omit [CharZero K] [CharZero E] in
theorem Jet.identity (t : Jet P z C Q U V d g j c q) (u : Data P H z)
    (e : op H C Q L=0) (R : E) (s : R=(L-P.i (2*d))/z) :
    P.i d * coefficient H z R =
    2*P.i d*mid P j z U - P.i g*R + z*V*L - 2*pre P g j z U^2 +
      pre P g j z U * H R - R*(H (H R)-H R) := by
  have p : L = P.i (2*d)+z*R := by
    rw [s,mul_div_cancel₀ _ u.nz,add_sub_cancel]
  have y : H L = z*(R+H R) := by
    rw [p,u.law.add,u.fixed,zero_add,prodD u.law,u.hz,mul_add]
  have x : H (H L) = z*(R+2*H R+H (H R)) := by
    rw [y,prodD u.law,u.hz,u.law.add]
    ring
  rw [op,x,y,p,t.force,t.slope,map_mul,map_ofNat] at e
  rw [coefficient,←mul_div_assoc,div_eq_iff u.nz,p,map_mul,map_ofNat]
  apply mul_left_cancel₀ u.nz
  unfold pre mid at e ⊢
  linear_combination e

theorem Jet.read_high (t : Jet P z C Q U V d g j c q) (u : Data P H z)
    (e : op H C Q L=0) (b : Value P L (2*d)) :
    ∃ X : K, Reading P H z L (2*d) X ((2*d*j-g*X-2*g^2)/d) := by
  obtain ⟨h,r⟩ := t.high u e b
  obtain ⟨X,w⟩ := u.full _ h
  refine ⟨X,b,w,r,?_⟩
  have a := t.pre_at u.vanish
  have i := u.quiet.small _ h
  have k := u.quiet.small _ i.reg
  have m := ((two P).mul (P.const d)).mul (t.mid_at u.vanish)
  have v := ((m.sub ((P.const g).mul w)).add ((u.vanish.mul t.other).mul b)).sub
    ((two P).mul (a.pow 2))
  have l := (v.add (a.mul i)).sub (w.mul (k.sub i))
  simp only [zero_mul,mul_zero,add_zero,sub_zero] at l
  exact (P.const d).reduce t.nonzero l (t.identity u e _ rfl)

end
end Three.LineTrial
