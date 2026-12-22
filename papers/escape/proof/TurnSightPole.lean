import TurnSightOrder

/-! Any finite pole of the scaled angular sum away from zero has unit gap and is a pole of total energy. -/
namespace Three.TurnSight
noncomputable section
open TurnField TurnRead TurnProject TurnAxis IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x y L w' : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


omit [CharZero K] [CharZero E] in
theorem high (t : Support φ A F H) (j : Prime p)
    (u : A∈atPrime φ j) (v : IsoCover.good (atPrime φ j) D Z A F)
    (r : L∈atPrime φ j) (l : gap φ A σ*(L*F)∉atPrime φ j) :
    gap φ A σ∈atPrime φ j ∧ (gap φ A σ)⁻¹∈atPrime φ j ∧ H∉atPrime φ j := by
  let S:=atPrime φ j
  have y:gap φ A σ∈S:=S.sub_mem u (image φ j _)
  refine ⟨y,?_,?_⟩
  · by_contra b
    apply l
    rw [mul_left_comm]
    exact S.mul_mem r (clears v y b)
  rcases v with f|⟨k,w,s⟩
  · exact (l (S.mul_mem y (S.mul_mem r f))).elim
  exact t p j u k w.toLocal s

variable (t : LineField.Chart φ D Z δ)
include t

theorem clear_at (m : Axis δ a b h u v r s σ B w) {i : K} (n : i≠0) :
    IsoCover.good (place t i).S D Z (IsoCover.base φ a b) (IsoCover.field φ u v r s) := by
  have d : ¬ (X-C i)∣X:=by
    intro e
    have h:=dvd_iff_isRoot.mp e
    exact n (by simpa [IsRoot] using h)
  exact ((TurnAxis.conditions t m).away _ (prime_X_sub_C i) d).2

end
end Three.TurnSight
