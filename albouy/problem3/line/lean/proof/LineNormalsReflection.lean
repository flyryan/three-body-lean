import LineNormalsDirection

/-! The conjugate equation makes two nonparallel terms independent -/
namespace Three.LineNormals
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare ComplexConjugate
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {N : ℕ} {c : ℕ → E} {A B F : Ray ℂ} {S : Subring K} {x y : ℂ} {r s t : ℝ}


lemma reflected (a : valid A) (b : valid B) (e : A.a ≠ B.a) :
    conj (pair A B) = pair A B / B.a := by
  have p := a.1
  have q := b.1
  have u := sub_ne_zero.mpr e
  have v : A.a⁻¹ - B.a⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne e)
  rw [pair,map_div₀,map_mul,map_add,map_sub,b.2.2.2,a.2.2.1,b.2.2.1]
  apply (div_eq_iff v).mpr
  field_simp
  ring

lemma vanish (a : valid A) (b : valid B) (f : valid F) (i : A.a ≠ B.a)
    (j : A.a ≠ F.a) (k : B.a ≠ F.a) (q : total A B F = 0) : pair A B = 0 := by
  unfold total at q
  have r := congrArg (conj : ℂ → ℂ) q
  rw [map_add,reflected a b i,reflected a f j,map_zero] at r
  have p := b.1
  have s := f.1
  field_simp at r
  apply (mul_eq_zero.mp (show pair A B * (F.a-B.a) = 0 by
    linear_combination r - B.a*q)).resolve_right
  exact sub_ne_zero.mpr k.symm

lemma nonzero (a : valid A) (b : valid B) (f : valid F) (i : A.a ≠ B.a)
    (j : A.a ≠ F.a) (k : B.a ≠ F.a) : total A B F ≠ 0 := by
  intro h
  have x := vanish a b f i j k h
  have y := vanish a f b j i k.symm (by rw [total,add_comm];exact h)
  have u := (mul_eq_zero.mp ((div_eq_zero_iff.mp x).resolve_right
    (sub_ne_zero.mpr i))).resolve_left b.2.1
  have v := (mul_eq_zero.mp ((div_eq_zero_iff.mp y).resolve_right
    (sub_ne_zero.mpr j))).resolve_left f.2.1
  exact k (add_left_cancel (u.trans v.symm))

end
end Three.LineNormals
