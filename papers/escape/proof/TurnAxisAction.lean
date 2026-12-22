import TurnAxisForm

/-! Scale derivative and exact primitive of the centrifugal potential. -/
namespace Three.TurnAxis
noncomputable section
open TurnField TurnRead TurnTest TurnProject IsoCover IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


variable (t : LineField.Chart φ D Z δ) (n : gap φ A σ≠0)
include t n

omit [CharZero K] [CharZero E] in
theorem weight (z : Z A=0) (e : δ σ=0) (f : δ B= -2*B) :
    Z (spin φ A σ B)= -2*spin φ A σ B := by
  have m : Z (gap φ A σ)=0:=by rw [gap,t.dy.sub,z,(t.value _).2,e,map_zero,map_zero,sub_zero]
  rw [spin,IsoRatio.quotient t.dy (pow_ne_zero 2 n),(t.value _).2,f,
    map_mul,map_neg,map_ofNat,map_mul,map_neg,map_ofNat,pow_two,prodD t.dy (gap φ A σ),
    m,zero_mul,mul_zero,add_zero,mul_zero,zero_div,sub_zero,mul_div_assoc]

omit [CharZero K] [CharZero E] in
theorem descent (B : K) : gap φ A σ * D (spin φ A σ B)= -2*D A*spin φ A σ B := by
  have m : D (gap φ A σ)=D A:=by rw [gap,t.dx.sub,(t.value _).1,sub_zero]
  have k:=congrArg D (square n B)
  rw [prodD t.dx,pow_two,prodD t.dx (gap φ A σ),m,(t.value _).1] at k
  apply mul_left_cancel₀ n
  linear_combination k

omit [CharZero K] [CharZero E] in
theorem exact_along (z : Z A=0) (e : δ σ=0) (f : δ B= -2*B) (k : δ h=0)
    (l : Z F= -F) : IsoResidue.along D Z A (full φ A F h σ B)= -D (part φ A F σ B) := by
  have j:=descent t n B
  unfold gap at j
  rw [full,part,IsoResidue.along,t.dy.add,t.dy.add,t.dx.add,t.dx.add,t.dx.add,
    prodD t.dx A,prodD t.dx (φ (C σ)),(t.value _).2,k,map_zero,map_zero,
    (t.value _).1,(t.value _).1,weight t n z e f,l]
  linear_combination -j

end
end Three.TurnAxis
