import LineTrialLow

/-! First regularity for the larger leading value. -/
namespace Three.LineTrial
noncomputable section
open ZPlane LogPole LineValue LineTame LineBinary
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z L C Q U V : E} {d g j c q X Y : K}


theorem Jet.high (t : Jet P z C Q U V d g j c q) (u : Data P H z)
    (e : op H C Q L=0) (b : Value P L (2*d)) :
    (L-P.i (2*d))/z ∈ P.S ∧ H L/z ∈ P.S := by
  obtain ⟨i,k⟩ := t.leading u.vanish
  apply high_regular u i k b e t.nonzero
  have eq : op H C Q (P.i (2*d))/z =
      P.i (2*d)*(P.i g-z^2*V)+2*C*pre P g j z U := by
    rw [div_eq_iff u.nz,op,u.fixed,show H 0=0 by simpa only [map_zero] using u.fixed 0,
      t.force,t.slope,map_mul,map_ofNat]
    ring
  rw [eq]
  exact P.S.add_mem (P.S.mul_mem (P.constant _) (P.S.sub_mem (P.constant _)
    (P.S.mul_mem (P.S.pow_mem u.vanish.reg _) t.other.reg)))
    (P.S.mul_mem (P.S.mul_mem (two P).reg i.reg) (t.pre_at u.vanish).reg)

def coefficient (H : E → E) (z Y : E) := (2*H (H Y) - H Y)/z

structure Reading (P : LineValue.Point K E) (H : E → E) (z L : E) (l X Y : K) : Prop where
  leading : Value P L l
  start : Value P ((L-P.i l)/z) X
  rate : H L/z ∈ P.S
  result : Value P (coefficient H z ((L-P.i l)/z)) Y

end
end Three.LineTrial
