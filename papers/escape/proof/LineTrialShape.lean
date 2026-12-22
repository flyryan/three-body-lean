import LineBinaryFinal

/-! A common expansion of the two force coefficients near a binary direction. -/
namespace Three.LineTrial
noncomputable section
open ZPlane LogPole LineValue LineTame LineBinary
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z L C Q U V : E} {d g j c q X Y : K}


def mid (P : LineValue.Point K E) (j : K) (z U : E) := P.i j + z*U
def pre (P : LineValue.Point K E) (g j : K) (z U : E) := P.i g + z*mid P j z U

structure Jet (P : LineValue.Point K E) (z C Q U V : E) (d g j c q : K) : Prop where
  nonzero : d≠0
  third : Value P U c
  other : Value P V q
  force : C= -P.i d + z*pre P g j z U
  slope : Q=4*P.i d-P.i g*z+z^3*V

omit [CharZero K] [CharZero E] in
theorem Jet.mid_at (t : Jet P z C Q U V d g j c q) (h : Value P z 0) :
    Value P (mid P j z U) j := by
  simpa [mid] using (P.const j).add (h.mul t.third)

omit [CharZero K] [CharZero E] in
theorem Jet.pre_at (t : Jet P z C Q U V d g j c q) (h : Value P z 0) :
    Value P (pre P g j z U) g := by
  simpa [pre] using (P.const g).add (h.mul (t.mid_at h))

omit [CharZero K] [CharZero E] in
theorem Jet.leading (t : Jet P z C Q U V d g j c q) (h : Value P z 0) :
    Value P C (-d) ∧ Value P Q (4*d) := by
  rw [t.force,t.slope]
  have a : Value P 4 4 := by simpa using P.nat 4
  exact ⟨by simpa using (P.const d).neg.add (h.mul (t.pre_at h)),
    by simpa using ((a.mul (P.const d)).sub ((P.const g).mul h)).add ((h.pow 3).mul t.other)⟩

end
end Three.LineTrial
