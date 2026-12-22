import LineForceNear

/-! Force expansion where the signed sum of the two gaps vanishes. -/
namespace Three.LineForce
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {s z A B x : E} {a b c : K}


omit [CharZero K] [CharZero E] in
theorem outer (h : Value P z 0) (n : z≠0) (b : K) (d : a+c≠0) :
    ∃ U V, LineTrial.Jet P z (z^2*turn (P.i a) (P.i b) (P.i c) (z-1))
        (z^3*fieldQ (P.i a) (P.i b) (P.i c) (z-1)) U V (a+c) c (-2*b)
        (a-b-c) (3*a-b-3*c) := by
  have m : Value P (1-z) 1 := by simpa using P.one.sub h
  have v := m.ne one_ne_zero
  have i : z-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v))
  have o : 1+(z-1) = z := by ring
  have k₀ : 1+(z-1) ≠ 0 := by rwa [o]
  have r := ((P.const a).add (P.const b)).sub ((((P.const b).mul
    ((LineBinary.two P).sub h)).add (P.const c)).div (m.pow 2) (by simp))
  have l : Value P 3 3 := by simpa using P.nat 3
  have k : Value P 4 4 := by simpa using P.nat 4
  have t := ((l.mul ((P.const a).add (P.const b))).add
    ((P.const c).div (m.pow 2) (by simp))).sub
    ((k.mul ((P.const b).add (P.const c))).div (m.pow 3) (by simp))
  refine ⟨_,_,d,adjust r ?_,adjust t ?_,?_,?_⟩
  · simp;ring
  · simp;ring
  · rw [torque _ _ _ i k₀,o]
    unfold pre mid
    simp only [map_add,map_neg,map_mul,map_ofNat]
    field_simp
    ring
  rw [LineForce.split]
  unfold Δ
  rw [o]
  simp only [map_add]
  field_simp
  ring

end
end Three.LineForce
