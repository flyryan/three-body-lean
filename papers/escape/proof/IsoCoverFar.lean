import IsoCoverZero

/-! The finite values at infinity follow from proper rational fractions. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


variable (t : LineField.Chart φ D Z δ)
include t
omit [CharZero K] [CharZero E] in
theorem reciprocal (u r : K) : LineField.limit φ (φ (C r) / gap φ u) 0 := by
  rw [gap,map_sub]
  exact LineField.limit.fraction t.inj r u

omit [CharZero K] [CharZero E] in
theorem far_pair (u v r : K) : LineField.limit φ (pair φ u v r) 0 := by
  have i : LineField.limit φ (φ X / gap φ v) 1 := by
    have j := (LineField.limit.scalar φ 1).add (reciprocal t v v)
    have m : φ (C (1:K)) + φ (C v)/gap φ v=φ X/gap φ v := by
      have w:=nz_gap t.inj v
      rw [map_one,map_one]
      field_simp
      rw [gap,map_sub,sub_add_cancel]
    rwa [m,add_zero] at j
  have z := (reciprocal t u r).mul i
  rwa [div_mul_div_comm,zero_mul] at z

omit [CharZero K] [CharZero E] in
theorem far (h u v r s : K) :
    IsoGlobal.bounded φ (φ (C h)+field φ u v r s) :=
  ⟨_,(LineField.limit.scalar φ h).add ((far_pair t u v r).add (far_pair t 1 (-1) s))⟩

omit [CharZero K] [CharZero E] in
theorem invx : LineField.limit φ (φ X)⁻¹ 0 := by
  simpa using LineField.limit.fraction t.inj 1 0

omit [CharZero K] [CharZero E] in
theorem far_speed (a b : K) : IsoGlobal.bounded φ (D (base φ a b)) := by
  rw [speed t]
  have j:LineField.limit φ (1:E) 1 := by simpa using LineField.limit.scalar φ 1
  have k:=(invx t).mul (invx t)
  rw [←pow_two,inv_pow] at k
  exact ⟨_,(LineField.limit.scalar φ b).mul (j.sub k)⟩

omit [CharZero K] [CharZero E] in
theorem far_slope (a b : K) : IsoGlobal.bounded φ (base φ a b/φ X) := by
  have j:LineField.limit φ (1:E) 1 := by simpa using LineField.limit.scalar φ 1
  have e : base φ a b/φ X = φ (C a)*(φ X)⁻¹ + φ (C b)*(1+(φ X)⁻¹*(φ X)⁻¹) := by
    rw [base,div_eq_mul_inv,add_mul,mul_assoc (φ (C b)),add_mul,mul_inv_cancel₀ (nzX t.inj)]
  rw [e]
  exact ⟨_,((LineField.limit.scalar φ a).mul (invx t)).add
    ((LineField.limit.scalar φ b).mul (j.add ((invx t).mul (invx t))))⟩
end
end Three.IsoCover
