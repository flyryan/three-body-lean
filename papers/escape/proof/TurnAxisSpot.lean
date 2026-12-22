import TurnAxisRegular

/-! The critical values survive because the angular gap is a unit at both critical places. -/
namespace Three.TurnAxis
noncomputable section
open TurnField TurnRead TurnTest TurnProject IsoCover IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


variable (t : LineField.Chart φ D Z δ)
include t

theorem critical {y i : K} {A F : E} (m : IsoResidue.Branch (place t y).S (place t y).u A F D Z)
    (d : δ y=0) (l : Value (place t y) (D A*F) i)
    (j : (gap φ A σ)⁻¹∈(place t y).S)
    (a : Z A=0) (f : Z F= -F) (g : δ σ=0) (k : δ h=0)
    (v : Z (spin φ A σ B)= -2*spin φ A σ B) :
    Spot (place t y) D Z A (full φ A F h σ B) (part φ A F σ B) F i := by
  let S:=(place t y).S
  have r : φ (C σ)∈S:=at_c t y σ |>.reg
  have u : φ (C h)∈S:=at_c t y h |>.reg
  have w : spin φ A σ B∈S:=by
    rw [spin,div_eq_mul_inv,←inv_pow]
    exact S.mul_mem (at_c t y B).reg (S.pow_mem j 2)
  have q:Z (φ (C σ))=0:=by rw [(t.value _).2,g,map_zero,map_zero]
  have b:Z (φ (C h))=0:=by rw [(t.value _).2,k,map_zero,map_zero]
  apply TurnProject.shift m (fixed_gap t d).2 l
  · rw [full,add_right_comm,add_sub_cancel_right]
    exact S.add_mem u w
  · rw [full,part]
    convert S.sub_mem (S.mul_mem m.ori (S.add_mem u w)) (S.mul_mem r w) using 1
    ring
  · rw [full,t.dy.add,t.dy.add,b,f,v]
    convert S.sub_mem u w using 1
    ring
  rw [part,t.dy.add,prodD t.dy,prodD t.dy,a,f,q,v]
  convert S.neg_mem (S.mul_mem r w) using 1
  ring

end
end Three.TurnAxis
