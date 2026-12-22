import TurnRationalFar

/-! All possible finite poles belong to the four original denominator locations. -/
namespace Three.TurnRational
noncomputable section
open TurnField TurnRead TurnProject IsoCover IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


variable (t : LineField.Chart φ D Z δ)
include t

omit [CharZero K] [CharZero E] in
theorem numerator (j : Prime p) (a b σ : K) :
    TurnAxis.gap φ (base φ a b) σ*φ X ∈ atPrime φ j := by
  let R:=atPrime φ j
  have i:=image φ j X
  have e : TurnAxis.gap φ (base φ a b) σ*φ X=
      (φ (C a)-φ (C σ))*φ X + φ (C b)*(φ X*φ X+1) := by
    rw [TurnAxis.gap,base,sub_mul,add_mul,mul_assoc (φ (C b)),add_mul,inv_mul_cancel₀ (nzX t.inj)]
    ring
  rw [e]
  exact R.add_mem (R.mul_mem (R.sub_mem (image _ _ _) (image _ _ _)) i)
    (R.mul_mem (image _ _ _) (R.add_mem (R.mul_mem i i) R.one_mem))

omit [CharZero K] [CharZero E] in
theorem finite_pair (j : Prime p) (d : ¬p∣X-C u) (e : ¬p∣X-C v) (a b r σ : K) :
    TurnAxis.gap φ (base φ a b) σ*pair φ u v r∈atPrime φ j := by
  let R:=atPrime φ j
  rw [pair,div_eq_mul_inv,←mul_assoc,mul_left_comm (TurnAxis.gap φ _ _),mul_inv]
  exact R.mul_mem (R.mul_mem (image φ j _) (numerator t j a b σ))
    (R.mul_mem (Locus.inverse t.inj j d) (Locus.inverse t.inj j e))

end
end Three.TurnRational
