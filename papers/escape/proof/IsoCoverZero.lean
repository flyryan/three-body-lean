import IsoCoverFinite

/-! Clearing the pole at zero and evaluating the regular terms. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


variable (t : LineField.Chart φ D Z δ)
include t

omit [CharZero K] [CharZero E] in
theorem here (a b : K) : φ X*base φ a b ∈ atPrime φ prime_X := by
  let R:=atPrime φ prime_X
  have v:φ X*base φ a b = φ X*φ (C a) + φ (C b)*(φ X*φ X+1) := by
    rw [base,mul_add,mul_left_comm (φ X) (φ (C b)),mul_add,mul_inv_cancel₀ (nzX t.inj)]
  rw [v]
  exact R.add_mem (R.mul_mem (image _ _ _) (image _ _ _))
    (R.mul_mem (image _ _ _) (R.add_mem (R.mul_mem (image _ _ _) (image _ _ _)) R.one_mem))

lemma start (g : Fixed δ a b h u v r s) :
    φ (C h)+field φ u v r s ∈ atPrime φ prime_X := by
  have n:(0:K) ≠ -1 := by norm_num
  have l := ((at_c t 0 h).add ((at_pair t g.nz.symm g.nz'.symm r).add
    (at_pair t zero_ne_one n s))).reg
  exact IsoGlobal.transfer t.inj (prime_X_sub_C (0:K)) prime_X (by simp) l

end
end Three.IsoCover
