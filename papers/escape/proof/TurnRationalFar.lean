import TurnSightFinal

/-! The scaled four-pole sum is bounded at angular infinity. -/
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
theorem single (v : K) : limit φ (φ X/IsoCover.gap φ v) 1 := by
  have j := (limit.scalar φ 1).add (reciprocal t v v)
  have w : φ (C (1:K)) + φ (C v)/IsoCover.gap φ v=φ X/IsoCover.gap φ v := by
    have b:=nz_gap t.inj v
    rw [map_one,map_one]
    field_simp
    rw [IsoCover.gap,map_sub,sub_add_cancel]
  rwa [w,add_zero] at j

omit [CharZero K] [CharZero E] in
theorem one_pair (u v r : K) : limit φ (φ X*pair φ u v r) r := by
  have j:=((limit.scalar φ r).mul (single t u)).mul (single t v)
  have l:φ (C r)*(φ X/IsoCover.gap φ u)*(φ X/IsoCover.gap φ v)=φ X*pair φ u v r := by
    rw [pair]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rwa [l,mul_one,mul_one] at j

omit [CharZero K] [CharZero E] in
theorem far (a b u v r s σ L : K) :
    bounded φ (TurnAxis.gap φ (base φ a b) σ*(φ (C L)*field φ u v r s)) := by
  obtain ⟨c,w⟩:=far_slope t a b
  have m:=w.sub ((limit.scalar φ σ).mul (invx t))
  rw [←div_eq_mul_inv,←sub_div] at m
  have k:=(one_pair t u v r).add (one_pair t 1 (-1) s)
  rw [←mul_add] at k
  have z:=(limit.scalar φ L).mul (m.mul k)
  rw [←mul_assoc _ (φ X),div_mul_cancel₀ _ (nzX t.inj)] at z
  rw [mul_left_comm]
  exact ⟨_,z⟩

end
end Three.TurnRational
