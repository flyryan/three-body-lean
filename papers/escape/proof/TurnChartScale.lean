import TurnTestFinal

/-! Recover the ground field and constant values on the radial chart. -/
namespace Three.TurnChart
noncomputable section
open TurnField TurnRead TurnTest TurnProject IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {h b σ : FieldOf K} {A H U q W F x : E} {N : ℕ} {c : ℕ → E}


theorem constant (s : IsoDerivative.Scale K δ) (l : δ h=0) :
    ∃ a:K,h=scalar K a := by
  let v : K → K := fun _=>0
  let J : FieldOf K → FieldOf K := fun _=>0
  have a : Law v := by constructor <;> intros <;> simp [v]
  have w : Law J := by constructor <;> intros <;> simp [J]
  have t : Swap (put K) J δ v :=
    ⟨parameter K,w,s.law,a,rfl,s.radial,fun y=>by simp [J,v],s.fixed⟩
  exact t.restrict l

omit [CharZero K] [CharZero E] in
theorem radial (t : LineField.Chart φ D Z δ) (s : IsoDerivative.Scale K δ) :
    Z (radius φ)=radius φ := by
  rw [radius,(t.value _).2,s.radial]

omit [CharZero K] [CharZero E] in
theorem nz (t : Parameter φ) : radius φ ≠ 0 :=
  (map_ne_zero_iff _ t.inj).mpr (C_ne_zero.mpr
    ((map_ne_zero_iff _ (parameter K).inj).mpr X_ne_zero))

end
end Three.TurnChart
