import LineNormalsFinal

/-! A monic polynomial of least degree with a specified root -/
namespace Three.LineMinimal
noncomputable section
open ZPlane LinePole Polynomial
variable {E L : Type*} [Field E] [Field L] {D Z : E → E} {F : L → L} {j : E →+* L} {p q : E[X]} {s : L} {H : E} {i n : ℕ}


structure Least (j : E →+* L) (s : L) (p : E[X]) : Prop where
  monic : p.Monic
  root : eval₂ j s p = 0
  minimal : ∀ q : E[X], q ≠ 0 → eval₂ j s q = 0 → p.natDegree ≤ q.natDegree

lemma pick (x : AlgebraicOver j s) : ∃ p, Least j s p := by
  classical
  obtain ⟨p,b,e⟩ := x
  induction v : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    by_cases a : ∀ q : E[X], q ≠ 0 → eval₂ j s q = 0 → k ≤ q.natDegree
    · refine ⟨p*C (p.leadingCoeff)⁻¹,monic_mul_leadingCoeff_inv b,?_,?_⟩
      · rw [eval₂_mul,e,zero_mul]
      intro q h f
      exact (natDegree_mul_le.trans (by rw [natDegree_C,add_zero,v]; exact a q h f))
    push Not at a
    obtain ⟨q,g,w,r⟩ := a
    exact ih _ r q g w rfl

variable (l : Least j s p)
include l

lemma Least.positive : 0 < p.natDegree := by
  by_contra! g
  have e := l.root
  have h := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero g)
  rw [h,eval₂_C,map_eq_zero_iff j j.injective] at e
  exact l.monic.ne_zero (h.trans (by rw [e,map_zero]))

lemma Least.remove (y : s ≠ 0) (k : eval₂ j s q = 0) (e : q.coeff 0 = 0)
    (a : q.natDegree ≤ p.natDegree) : q = 0 := by
  have u := divX_mul_X_add q
  rw [e,map_zero,add_zero] at u
  rw [←u,eval₂_mul,eval₂_X] at k
  have h := (mul_eq_zero.mp k).resolve_right y
  by_cases b : q.divX = 0
  · simpa only [b,zero_mul] using u.symm
  have t := l.minimal _ b h
  have v := l.positive
  rw [natDegree_divX_eq_natDegree_tsub_one] at t
  omega

lemma Least.last (y : s ≠ 0) : p.coeff 0 ≠ 0 :=
  fun e => l.monic.ne_zero (l.remove y l.root e le_rfl)

end
end Three.LineMinimal
