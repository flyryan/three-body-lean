import OnePrime

/-! A quotient R is factorial whenever R[t] satisfies the preceding
criterion. We use t for translation along a null direction. -/
namespace Three
noncomputable section

variable {A B : Type} [CommRing A] [CommRing B]

lemma irred_constant [IsDomain B] {p : B} (h : Irreducible p) :
    Irreducible (Polynomial.C p) := by
  refine ⟨fun t => h.not_isUnit (Polynomial.isUnit_C.mp t),?_⟩
  intro f g e
  have n := e.symm.trans_ne (Polynomial.C_ne_zero.mpr h.ne_zero)
  have k := congrArg Polynomial.natDegree e
  rw [Polynomial.natDegree_C,Polynomial.natDegree_mul (left_ne_zero_of_mul n)
    (right_ne_zero_of_mul n)] at k
  have q := Polynomial.eq_C_of_natDegree_eq_zero (show f.natDegree=0 by omega)
  have r := Polynomial.eq_C_of_natDegree_eq_zero (show g.natDegree=0 by omega)
  rw [q,r,←map_mul] at e
  rw [q,r,Polynomial.isUnit_C,Polynomial.isUnit_C]
  exact h.isUnit_or_isUnit (Polynomial.C_injective e)

lemma OnePrime.quotient [UniqueFactorizationMonoid A] [IsDomain B] [WfDvdMonoid B]
    {f : A →+* Polynomial B} {a : A} {s : B}
    (v : OnePrime f a (Polynomial.C s)) :
    UniqueFactorizationMonoid B :=
  UniqueFactorizationMonoid.mk (fun {_} =>
    ⟨fun h => Polynomial.prime_C_iff.mp (v.lift_prime (irred_constant h)),Prime.irreducible⟩)

/-- Elements whose denominators are powers of one element. -/
def through (f : A →+* B) (a : A) : Subring B where
  carrier := {x | ∃ n : ℕ, ∃ r : A, f r=f a^n*x}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  add_mem' := by
    rintro x y ⟨n,p,e⟩ ⟨k,q,d⟩
    refine ⟨n+k,a^k*p+a^n*q,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,e,d,pow_add]
    ring
  neg_mem' := by
    rintro x ⟨n,p,e⟩
    exact ⟨n,-p,by rw [map_neg,e,mul_neg]⟩
  mul_mem' := by
    rintro x y ⟨n,p,e⟩ ⟨k,q,d⟩
    exact ⟨n+k,p*q,by rw [map_mul,e,d,pow_add];ring⟩

lemma through_self (f : A →+* B) (a x : A) : f x∈through f a :=
  ⟨0,x,by simp⟩

lemma polynomial_full (S : Subring (Polynomial B))
    (k : ∀ b, Polynomial.C b∈S) (x : Polynomial.X∈S) (p : Polynomial B) : p∈S := by
  induction p using Polynomial.induction_on' with
  | add p q a b => exact S.add_mem a b
  | monomial i a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial]
    exact S.mul_mem (k a) (S.pow_mem x _)

end
end Three
