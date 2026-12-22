import LineFieldFinite

/-! A purely algebraic value at infinity for rational functions in one variable. -/
namespace Three.LineField
noncomputable section
open ZPlane LinePole Locus Polynomial LogPole
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p g : K[X]} {x y H : E} {b : K} {S : Subring E} {N : ℕ} {c : ℕ → E} {a : K}


def limit (φ : K[X] →+* E) (x : E) (a : K) :=
  ∃ p q : K[X], q ≠ 0 ∧ x * φ q = φ p ∧ p.natDegree ≤ q.natDegree ∧
    p.coeff q.natDegree = a * q.leadingCoeff

theorem limit.mul (h : limit φ x a) (g : limit φ y b) : limit φ (x*y) (a*b) := by
  obtain ⟨p,q,n,j,d,e⟩ := h
  obtain ⟨s,t,m,k,u,v⟩ := g
  refine ⟨p*s,q*t,mul_ne_zero n m,?_,?_,?_⟩
  · rw [map_mul,map_mul,←j,←k]
    ring
  · rw [natDegree_mul n m];exact natDegree_mul_le.trans (Nat.add_le_add d u)
  rw [natDegree_mul n m,coeff_mul_add_eq_of_natDegree_le d u,e,v,leadingCoeff_mul]
  ring

theorem limit.add (h : limit φ x a) (g : limit φ y b) : limit φ (x+y) (a+b) := by
  obtain ⟨p,q,n,j,d,e⟩ := h
  obtain ⟨s,t,m,k,u,v⟩ := g
  refine ⟨p*t+q*s,q*t,mul_ne_zero n m,?_,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,←j,←k]
    ring
  · rw [natDegree_mul n m]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add d le_rfl))
      (natDegree_mul_le.trans (Nat.add_le_add le_rfl u)))
  rw [natDegree_mul n m,coeff_add,coeff_mul_add_eq_of_natDegree_le d (le_refl t.natDegree),
    coeff_mul_add_eq_of_natDegree_le (le_refl q.natDegree) u,e,v,leadingCoeff_mul,coeff_natDegree,
    coeff_natDegree]
  ring

theorem limit.sub (h : limit φ x a) (g : limit φ y b) : limit φ (x-y) (a-b) := by
  obtain ⟨p,q,n,j,d,e⟩ := g
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add ⟨-p,q,n,by rw [neg_mul,j,map_neg],by rwa [natDegree_neg],
    by rw [coeff_neg,e,neg_mul]⟩

end
end Three.LineField
