import LineTrialResidual

/-! The smaller leading value forces one exact condition on the cubic coefficients. -/
namespace Three.LineTrial
noncomputable section
open ZPlane LogPole LineValue LineTame LineBinary
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z L C Q U V : E} {d g j c q X Y : K}


omit [CharZero K] [CharZero E] in
theorem Jet.rem_at (t : Jet P z C Q U V d g j c q) (h : Value P z 0) (Y : K) :
    Value P (rem P d g j Y z U V) (witness d g j c q) := by
  have a : Value P (trial P d g Y z) (d/2) := by
    unfold trial
    simpa using ((P.const (d/2)).add ((P.const (-g)).mul h)).add ((P.const Y).mul (h.pow 2))
  have b : Value P (7/2) (7/2) := by simpa only [map_div₀,map_ofNat] using P.const (7/2)
  have e := t.pre_at h
  have r := ((b.neg.mul (P.const d)).mul t.third).add
    (((two P).mul (t.mid_at h)).mul (e.add (P.const g)))
  have s := (r.add (((P.const g).sub e).mul (P.const Y))).sub (t.other.mul a)
  unfold rem witness
  convert s using 1
  ring

theorem Jet.low (t : Jet P z C Q U V d g j c q) (u : Data P H z)
    (h : 4*d*Y=2*g^2-7*d*j) (e : op H C Q L=0) (b : Value P L (d/2)) :
    witness d g j c q = 0 ∧ ∃ R ∈ P.S, L=trial P d g Y z+z^3*R := by
  obtain ⟨i,k⟩ := t.leading u.vanish
  exact low_regular u i k b e t.nonzero (-g) Y (witness d g j c q) (trial P d g Y z) rfl
    (by rw [t.remainder u h];exact t.rem_at u.vanish Y)

end
end Three.LineTrial
