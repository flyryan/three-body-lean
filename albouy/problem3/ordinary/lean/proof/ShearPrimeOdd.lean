import ForceValueFinal

/-! A rational square has even order at a polynomial prime. -/
namespace Three.ShearPrime
noncomputable section
open Polynomial SquareClasses ZPlane
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {p q r a b : E[X]} {x y v w : V E} {D : E → E} {d : Law D} {l h : E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma odd (j : Prime p) (u : p.natDegree=2) (n : b≠0)
    (e : a*a=p*r*(b*b)) : p ∣ r := by
  induction hk : b.natDegree using Nat.strong_induction_on generalizing a b with
  | ind k ih =>
    obtain ⟨m,rfl⟩ : p ∣ a := by
      apply j.dvd_of_dvd_pow (n:=2)
      rw [pow_two,e]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have v : p*(m*m)=r*(b*b) := by
      apply mul_left_cancel₀ j.ne_zero
      linear_combination e
    have t : p ∣ r*(b*b) := v ▸ dvd_mul_right _ _
    rcases j.dvd_or_dvd t with z|z
    · exact z
    obtain ⟨c,rfl⟩ : p ∣ b := j.dvd_of_dvd_pow (n:=2) (by rw [pow_two];exact z)
    have c₀ := right_ne_zero_of_mul n
    have w : c.natDegree<k := by
      rw [←hk,natDegree_mul j.ne_zero c₀,u]
      omega
    apply ih c.natDegree w (a:=m) c₀ _ rfl
    apply mul_left_cancel₀ j.ne_zero
    linear_combination v

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma extra (i : Prime p) (j : Prime q) (u : p.natDegree=2) (v : q.natDegree=2)
    (a₀ : ¬p ∣ q) (b₀ : ¬q ∣ p) (n : b≠0) (r₀ : r≠0) (w : r.natDegree≤2)
    (e : a*a=p*q*r*(b*b)) : False := by
  have i₁ := odd i u n (r:=q*r) (a:=a) (by rw [e,mul_assoc p q r])
  have i₂ := odd j v n (r:=p*r) (a:=a) (by rw [e,mul_comm p q,mul_assoc q p r])
  obtain ⟨c,rfl⟩ := (i.dvd_or_dvd i₁).resolve_left a₀
  have h := (j.dvd_or_dvd ((j.dvd_or_dvd i₂).resolve_left b₀)).resolve_left b₀
  have t := right_ne_zero_of_mul r₀
  have z := natDegree_le_of_dvd h t
  rw [natDegree_mul i.ne_zero t,u] at w
  omega

end
end Three.ShearPrime
