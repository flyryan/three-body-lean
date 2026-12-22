import LineForceSlope

/-! Force expansion at a zero of an adjacent gap. -/
namespace Three.LineForce
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {s z A B x : E} {a b c : K}


omit [CharZero K] [CharZero E] in
theorem adjust {x : E} {a b : K} (h : Value P x a) (e : a=b) : Value P x b := e ▸ h

omit [CharZero K] [CharZero E] in
theorem near (h : Value P z 0) (n : z≠0) (a : K) (d : b+c≠0) :
    ∃ U V, LineTrial.Jet P z (z^2*turn (P.i a) (P.i b) (P.i c) z)
        (z^3*fieldQ (P.i a) (P.i b) (P.i c) z) U V (b+c) (-c) 0
        (3*a+b+c) (7*a+3*b+3*c) := by
  have m : Value P (1+z) 1 := by simpa using P.one.add h
  have v := m.ne one_ne_zero
  have r := ((P.const a).add (P.const b)).add ((((P.const a).mul
    ((LineBinary.two P).add h)).add (P.const c)).div (m.pow 2) (by simp))
  have l : Value P 3 3 := by simpa using P.nat 3
  have k : Value P 4 4 := by simpa using P.nat 4
  have t := ((l.mul ((P.const a).add (P.const b))).sub
    ((P.const c).div (m.pow 2) (by simp))).add
    ((k.mul ((P.const a).add (P.const c))).div (m.pow 3) (by simp))
  refine ⟨_,_,d,adjust r ?_,adjust t ?_,?_,?_⟩
  · simp;ring
  · simp;ring
  · rw [torque _ _ _ n v]
    unfold pre mid
    simp only [map_add,map_neg,map_zero]
    field_simp
    ring
  rw [LineForce.split]
  unfold Δ
  simp only [map_add,map_neg]
  field_simp
  ring

end
end Three.LineForce
