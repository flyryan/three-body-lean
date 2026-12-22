import IsoCoverCross

/-! The two critical readings are opposite without any reality assumption. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


variable (t : LineField.Chart φ D Z δ)
include t

lemma at_special (q : w^2=1) (j : w≠u) (l : w≠v) (r s a b : K) :
    Value (place t w) (D (base φ a b) * field φ u v r s) (b*s/w) := by
  have n : w≠0 := by intro e;rw [e,zero_pow (by decide : 2≠0)] at q;exact zero_ne_one q
  have k := speed t a b
  have g : Value (place t w) (D (base φ a b)) 0 := by
    rw [k]
    have z := (at_c t w b).mul ((place t w).one.sub (((at_x t w).pow 2).inv (pow_ne_zero _ n)))
    simpa only [q,inv_one,sub_self,mul_zero] using z
  have eq : D (base φ a b) * pair φ 1 (-1) s = φ (C b) * φ (C s) / φ X := by
    have i : gap φ 1 * gap φ (-1) = φ X^2 - 1 := by
      simp only [gap,map_sub,map_one,map_neg]
      ring
    have m : φ X^2-1≠0 := by rw [←i];exact mul_ne_zero (nz_gap t.inj _) (nz_gap t.inj _)
    have e:=nzX t.inj
    rw [k,pair,i]
    field_simp
  rw [field,mul_add,eq]
  have d:=g.mul (at_pair t j l r)
  rw [zero_mul] at d
  simpa only [zero_add] using d.add (((at_c t w b).mul (at_c t w s)).div (at_x t w) n)

lemma readings (g : Fixed δ a b h u v r s) :
    Value (place t 1) (D (base φ a b) * field φ u v r s) (b*s) ∧
    Value (place t (-1)) (D (base φ a b) * field φ u v r s) (-(b*s)) := by
  constructor
  · simpa using at_special t (by norm_num : (1:K)^2=1) g.left.symm g.left'.symm r s a b
  simpa only [div_neg,div_one] using at_special t (by norm_num : (-1:K)^2=1) g.right.symm g.right'.symm r s a b
end
end Three.IsoCover
