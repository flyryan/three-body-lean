import TurnCriticalBound

/-! Differentiating the second-order relation along the pole. -/
namespace Three.TurnCritical
noncomputable section
open LogPole LinePole IsoResidue
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {D Z : E → E}
  {u A H U L P Q B x y w : E} {N : ℕ} {c : ℕ → E}


variable (m : End S u A H U D Z)
include m

omit [CharZero E] in
lemma End.small (g : H*x ∈ S) : Multiple S u x := by
  refine ⟨_,S.mul_mem g m.pole.inv,?_⟩
  have := m.pole.ne
  have e:=m.ne
  field_simp

omit [CharZero E] in
lemma End.inverse : H⁻¹∈S := by
  have b := S.mul_mem m.reg m.pole.inv
  rwa [mul_inv,←mul_assoc,mul_inv_cancel₀ m.ne,one_mul] at b

omit [CharZero E] in
lemma End.scale (z : Law Z) (i : Z u=0) (v : H*x∈S) :
    Multiple S u x ∧ Multiple S u (Z x) :=
  ⟨m.small v,TurnPole.tangent z m.stableZ i (m.small v)⟩

omit [CharZero E] in
lemma End.twice (z : Law Z) (i : Z u=0) (v : H^2*x∈S) :
    Multiple S u (H*x) ∧ Multiple S u (H*Z x) := by
  rw [pow_two,mul_assoc] at v
  obtain ⟨b,w⟩:=m.scale z i v
  have t:=S.sub_mem (S.mul_mem m.correction m.inverse) S.one_mem
  have y:=w.minus (b.times t)
  rw [prodD z] at y
  refine ⟨b,?_⟩
  convert y using 1
  have :=m.pole.ne
  field_simp
  ring

omit [CharZero E] in
theorem End.critical_scale (z : Law Z) (i : Z u=0) (f : Z (D A)=0)
    (v : H^2*(3*x+(N:E)*D A)∈S) (g : Z x=D A*w) :
    Multiple S u (3*(D A*H)*w) := by
  have h:=(m.twice z i v).2
  have b : Z 3=0 := by simpa using LineField.number z 3
  simp only [z.add,prodD z,b,g,f,LineField.number z] at h
  convert h using 1
  ring

end
end Three.TurnCritical
