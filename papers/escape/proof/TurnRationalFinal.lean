import TurnRationalPlaces

/-! The place T equals one always supplies a finite pole. -/
namespace Three.TurnRational
noncomputable section
open TurnField TurnRead TurnProject IsoCover IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


variable (t : LineField.Chart φ D Z δ)
include t

theorem witness (g : TurnAxis.Axis δ a b h u v r s σ B w) {z : K} (k : z≠0) :
    TurnAxis.gap φ (base φ a b) σ*(φ (C z)*field φ u v r s)∉(place t 1).S := by
  intro m
  let P:=place t 1
  obtain ⟨l,_⟩:=IsoCover.ends t g.toFixed
  have i:=TurnAxis.shift_value t one_ne_zero a b σ
  have j:=sub_ne_zero.mpr g.gap1
  have b₁:=P.S.mul_mem (i.unit j) m
  rw [inv_mul_cancel_left₀ (i.ne j)] at b₁
  have u:=at_c t 1 z
  have b₂:=P.S.mul_mem (u.unit k) b₁
  rw [inv_mul_cancel_left₀ (u.ne k)] at b₂
  exact P.loc.impossible ⟨_,b₂,rfl⟩ l.pole.inv (mul_ne_zero P.loc.ne l.pole.ne)

end
end Three.TurnRational
