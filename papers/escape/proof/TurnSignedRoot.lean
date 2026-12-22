import TurnSignedCritical

/-! The two roots of A=1 need not be real. -/
namespace Three.TurnSigned
noncomputable section
open TurnField TurnAxis IsoParameters IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {k j h I B r s σ t : K} {N : ℕ} {c : ℕ → E}


def upper (k j I : K) := (-1+I*j)/k
def lower (k j I : K) := (-1-I*j)/k

omit [CharZero K] in
theorem pair (g : IsoParameters.Shape k j) (m : I^2= -1) :
    upper k j I * lower k j I=1 := by
  have n:=g.nk
  rw [upper,lower]
  field_simp
  linear_combination g.relation-j^2*m

omit [CharZero K] in
theorem upper_ne (g : IsoParameters.Shape k j) (m : I^2= -1) : upper k j I≠0 :=
  left_ne_zero_of_mul (show upper k j I * lower k j I ≠ 0 by rw [pair g m];exact one_ne_zero)

omit [CharZero K] in
theorem target (g : IsoParameters.Shape k j) (m : I^2= -1) :
    IsoCover.read (shift k j) (scale k j) (upper k j I)=1 := by
  have e : (upper k j I)⁻¹=lower k j I := by
    apply mul_left_cancel₀ (upper_ne g m)
    rw [mul_inv_cancel₀ (upper_ne g m),pair g m]
  have n:=g.nk
  have w:=g.nj
  rw [IsoCover.read,e,upper,lower,shift,scale]
  field_simp
  linear_combination -g.relation

omit [CharZero K] in
theorem fixed (g : Input δ k j h r s) (d : Law δ) (j' : δ I=0) :
    δ (upper k j I)=0 := by
  rw [upper,IsoRatio.quotient d g.nk,d.add,d.neg,d.one,prodD d,j',g.dj,g.dk]
  ring

end
end Three.TurnSigned
