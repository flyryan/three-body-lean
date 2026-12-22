import Classification

/-! Constructing free streaming from independent Cartesian
coordinates. There is no differential-field structure among the
hypotheses of the resulting existence theorem. -/
namespace Three
noncomputable section
open MvPolynomial

section coeff
variable {K : Type*} [Field K] {D : K → K}

def additive {A : Type*} [CommRing A] {D : A → A} (d : Law D) : A →+ A :=
  ⟨⟨D,d.zero⟩,d.add⟩

def extendCoeff (d : Law D) (p : Poly K) : Poly K := AddMonoidAlgebra.map (additive d) p

lemma coeff_extend (d : Law D) (p : Poly K) (m) :
    (extendCoeff d p).coeff m=D (p.coeff m) := rfl

lemma extend_law (d : Law D) : Law (extendCoeff d) := by
  constructor
  · intro p q
    apply MvPolynomial.ext
    intro m
    simp [coeff_extend,d.add]
  · intro p q
    apply MvPolynomial.ext
    intro m
    have eq {ι : Type} (s : Finset ι) (f : ι → K) :
        D (∑ i∈s, f i)=∑ i∈s, D (f i) := map_sum (additive d) f s
    simp [coeff_extend,coeff_mul,eq,prodD d,Finset.sum_add_distrib]

lemma extend_C (d : Law D) (x) : extendCoeff d (C x)=C (D x) := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_extend,coeff_C,coeff_C]
  split <;> simp [d.zero]

lemma extend_X (d : Law D) (i) : extendCoeff d (X i)=0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_extend,coeff_X]
  split <;> simp [d.zero,d.one]

lemma law_sum {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι) (f : ι → A → A)
    (h : ∀ i, Law (f i)) : Law (fun p => ∑ i ∈ s, f i p) := by
  constructor <;> intro p q
  · simp only [(h _).add,Finset.sum_add_distrib]
  · simp only [RingHom.id_apply,prodD (h _),Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

end coeff

variable {R K : Type*} [Field R] [Field K] {P : Cover K}

lemma Chart.partial_exists [CharZero K] (H : Chart R K P) (inj : Function.Injective H.atQ)
    (i : Idx) : ∃ D : K → K, Law D ∧ (∀ t∈P.base, D t=0) ∧
      ∀ j, D (pack P.x P.y j)=if j=i then 1 else 0 := by
  let δ : Poly R → K := fun f => H.atQ (pderiv i f)
  have l : Rule H.atQ δ := by
    constructor <;> intro p q
    · simp only [δ,map_add]
    · simp only [δ,pderiv_mul,map_add,map_mul]
  have a : ∀ p, H.atQ p=0 → δ p=0 := by
    intro p e
    rw [(map_eq_zero_iff _ inj).mp e,l.zero]
  obtain ⟨D,d,r⟩ := (descend l a).total
  have eq (p) : D (H.atQ p)=H.atQ (pderiv i p) := r _ _ ⟨p,rfl,rfl⟩
  refine ⟨D,d,?_,?_⟩
  · intro t ht
    rw [←H.base] at ht
    obtain ⟨z,rfl⟩ := ht
    have u := eq (C z)
    rwa [pderiv_C,map_zero,atQ,eval₂Hom_C] at u
  · intro j
    have u := eq (X j)
    have b : H.atQ (X j)=pack P.x P.y j := eval₂Hom_X' _ _ _
    rw [b] at u
    rw [u]
    by_cases e : j=i
    · subst j;simp
    · rw [ite_eq_right e,pderiv_X_of_ne e,map_zero]

theorem Chart.exists_free [CharZero K] (H : Chart R K P) (inj : Function.Injective H.atQ) :
    ∃ D : Poly K → Poly K, Free D P.x P.y ∧ ∀ t∈P.base, D (C t)=0 := by
  choose U u c x using H.partial_exists inj
  let f (i : Idx) := fun a => X i*extendCoeff (u i) a
  let D (p : Poly K) := ∑ i, f i p
  have d : Law D := law_sum _ f (fun i => (extend_law (u i)).scale _)
  have q (j) : D (C (pack P.x P.y j))=X j := by
    unfold D f
    rw [Finset.sum_eq_single j]
    · rw [extend_C,x,ite_eq_left rfl,map_one,mul_one]
    · intro i _ n
      rw [extend_C,x,ite_eq_right (Ne.symm n),map_zero,mul_zero]
    · simp
  refine ⟨D,⟨d,fun i => q (Sum.inl i),fun i => q (Sum.inr i),?_⟩,?_⟩
  · intro i;simp [D,f,extend_X]
  · intro t ht;simp [D,f,extend_C,fun i => c i t ht]

#print axioms Chart.exists_free
end
end Three
