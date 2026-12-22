import RightRadialFinal

/-! A fractional parameter belongs to any subfield containing its coordinate and constants. -/
namespace Three.RightField
noncomputable section
open Three RatioLocal Polynomial LineChart LinePolynomial
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}


lemma contains {i : K →+* E} {j : FieldOf K →+* E} {S : Subfield E}
    (m : Param i s j) (u : s∈S) (l : ∀ b,i b∈S) : j.fieldRange≤S := by
  have f (p : K[X]) : polyMap j p∈S := by
    induction p using Polynomial.induction_on' with
    | add p q a b => rw [map_add];exact S.add_mem a b
    | monomial n y =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,m.const,m.X]
      exact S.mul_mem (l y) (S.pow_mem u _)
  intro y h
  obtain ⟨p,q,n,_,e⟩:=LinePolynomial.cover j h
  have a : polyMap j q ≠ 0 := by
    intro e
    apply n
    apply (parameter K).inj
    apply j.injective
    rw [map_zero,map_zero]
    exact e
  have r:=S.div_mem (f p) (f q)
  rwa [←e,mul_div_cancel_left₀ _ a] at r

lemma two {L : Type} [Field L] {i : K →+* E} {j : FieldOf K →+* E}
    {u : L →+* E} {v : FieldOf L →+* E}
    (m : Param i s j) (r : Param u t v) (p : s*t= -1)
    (q : ∀ b,∃ c,u c=i b) : j.fieldRange≤v.fieldRange := by
  have t₀ : t≠0:=by intro a;rw [a,mul_zero] at p;exact neg_ne_zero.mpr one_ne_zero p.symm
  apply contains m
  · rw [(eq_div_iff t₀).mpr p]
    exact v.fieldRange.div_mem (v.fieldRange.neg_mem (v.fieldRange.one_mem)) ⟨_,r.var⟩
  intro b
  obtain ⟨c,e⟩:=q b
  exact ⟨_,(r.base c).trans e⟩

end
end Three.RightField
