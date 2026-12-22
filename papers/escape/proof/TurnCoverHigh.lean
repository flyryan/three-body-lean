import TurnCoverLow

/-! Every pole of the scaled angular function is available for the split-factor test. -/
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


theorem reach (j : Prime p) (e : scaled φ a b u v r s σ∉atPrime φ j) :
    ∃ Q, allowed φ Z a b (c N) Q ∧ Q.i=φ.comp C ∧ TurnSplit.unit Q (angular φ a b σ*radius φ) ∧
      Q.S=atPrime φ j := by
  obtain ⟨i,n,f,k,y⟩:=TurnRational.places t m.toFixed j e
  let P:=place t i
  rw [←y] at e
  have r:=support t (axis_gap t m) m.rotating (IsoCover.field φ u v r s) h
  have d:=IsoCover.at_base t n a b
  have v:=TurnSight.clear_at t m n
  obtain ⟨a₁,a₂⟩:=radius_unit (φ:=φ) (prime_X_sub_C i)
  obtain ⟨b₁,b₂,g⟩:=TurnSight.high r (prime_X_sub_C i) d.reg v a₁ e
  refine ⟨P,TurnSight.observation t l m o n f k g,rfl,⟨P.S.mul_mem b₁ a₁,?_⟩,y⟩
  rw [mul_inv]
  exact P.S.mul_mem b₂ a₂

theorem positions :
    TurnSplit.Positions φ (allowed φ Z a b (c N)) (angular φ a b σ*radius φ)
      (scaled φ a b u v r s σ) := by
  have n:coordinate K≠0:=(map_ne_zero_iff _ (parameter K).inj).mpr X_ne_zero
  have k:=TurnRational.witness t m n
  obtain ⟨Q,i,q,d,j⟩:=reach t l m o (prime_X_sub_C 1) k
  exact ⟨low t l m o,⟨Q,i,q,d,by rw [j];exact k⟩,fun _ =>reach t l m o,
    TurnRational.far t a b u v r s σ (coordinate K)⟩

end
end Three.TurnCover
