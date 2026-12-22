import TurnCoverNames

/-! A zero of the gap supplies the first angular observation. -/
namespace Three.TurnCover
noncomputable section
open TurnField TurnRead TurnProject TurnAxis IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : (FieldOf K)[X] →+* E} {D Z : E → E} {δ : FieldOf K → FieldOf K} 
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E} {p : (FieldOf K)[X]}
  {a b h u v r s w σ B : FieldOf K}

variable (t : LineField.Chart φ D Z δ) (l : IsoDerivative.Scale K δ)
  (m : Axis δ a b h u v r s σ B w)
  (o : Recurrence D (IsoResidue.along D Z (IsoCover.base φ a b))
    (solution φ a b h u v r s σ B) N c)
include t l m o


theorem low :
    ∃ P, allowed φ Z a b (c N) P ∧ P.i=φ.comp C ∧ Value P (angular φ a b σ*radius φ) 0 ∧
      scaled φ a b u v r s σ∈P.S := by
  let P:=place t w
  have v:=at_value t m
  have k := TurnSight.clears (TurnSight.clear_at t m m.point) v.reg
    (fun e => P.loc.impossible (Value.small.mp v) e (axis_gap t m))
  have z:=at_c t w (coordinate K)
  refine ⟨P,TurnSight.first t l m o,rfl,Value.small.mpr ((Value.small.mp v).times z.reg),?_⟩
  rw [scaled,mul_left_comm]
  exact P.S.mul_mem z.reg k

end
end Three.TurnCover
