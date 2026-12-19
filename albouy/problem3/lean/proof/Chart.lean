import Ambient

/-!
# Clearing position denominators

The raw polynomial ring has positions in the outer layer and velocities
in the coefficient layer. This order measures position degree directly.
-/
namespace Three
noncomputable section
open MvPolynomial SquareClasses
universe u
variable {K : Type u} [Field K]

/-- The subring of velocity polynomials admitting a common position
denominator over L. -/
def scaled (L : Subring (Poly K)) : Subring (Poly K) where
  carrier := {p | ∃ a : K, a≠0 ∧ C a∈L ∧ C a*p∈L}
  zero_mem' := ⟨1,one_ne_zero,by simp,by simp⟩
  one_mem' := ⟨1,one_ne_zero,by simp,by simp⟩
  add_mem' := by
    rintro p q ⟨a,na,ca,hp⟩ ⟨b,nb,cb,hq⟩
    refine ⟨a*b,mul_ne_zero na nb,by rw [map_mul];exact L.mul_mem ca cb,?_⟩
    rw [map_mul,show C a*C b*(p+q)=C b*(C a*p)+C a*(C b*q) by ring]
    exact L.add_mem (L.mul_mem cb hp) (L.mul_mem ca hq)
  neg_mem' := by
    rintro p ⟨a,na,ca,hp⟩
    exact ⟨a,na,ca,by rw [mul_neg]; exact L.neg_mem hp⟩
  mul_mem' := by
    rintro p q ⟨a,na,ca,hp⟩ ⟨b,nb,cb,hq⟩
    refine ⟨a*b,mul_ne_zero na nb,by rw [map_mul];exact L.mul_mem ca cb,?_⟩
    rw [map_mul,mul_mul_mul_comm]
    exact L.mul_mem hp hq

lemma into_scaled (L : Subring (Poly K)) : L ≤ scaled L :=
  fun _ h => ⟨1,one_ne_zero,by simp,by simpa using h⟩

def ratiosOf (L : Subring (Poly K)) := (scaled L).comap (C : K →+* Poly K)
lemma ratios_field (L : Subring (Poly K)) : FieldInside (ratiosOf L) := by
  rintro a ⟨d,nd,cd,da⟩ na
  refine ⟨a⁻¹,?_,mul_inv_cancel₀ na⟩
  rw [←map_mul] at da
  exact ⟨d*a,mul_ne_zero nd na,da,by rw [←map_mul,mul_inv_cancel_right₀ na];exact cd⟩

lemma coefficients_in {p : Poly K} {L : Subring (Poly K)}
    (vel : ∀ i, X i∈L) (hp : ∀ j, C (p.coeff j) ∈ L) : p∈L := by
  rw [p.as_sum]
  apply L.sum_mem
  intro d _
  rw [monomial_eq,Finsupp.prod]
  exact L.mul_mem (hp d) (L.prod_mem (fun i _ => L.pow_mem (vel i) _))

def Rigid (P : Cover K) (p : Poly K) : Prop :=
  ∀ σ : K →+* K, Fixes P σ → MvPolynomial.map σ p=p

lemma Rigid.coeffs {P : Cover K} {p : Poly K} (fix : Rigid P p) (j : Idx →₀ ℕ) :
    ∀ σ : K →+* K, Fixes P σ → σ (p.coeff j)=p.coeff j := by
  intro σ s
  rw [←coeff_map,fix σ s]

/-- An algebraic chart. The constants in the raw polynomial ring are
exactly the chosen coefficient field. -/
structure Chart (R K : Type*) [Field R] [Field K] (P : Cover K) where
  e : R →+* K
  base : e.range=P.base

abbrev Raw (R : Type*) [CommRing R] := Poly (Poly R)
variable {R : Type*} [Field R] {P : Cover K}
namespace Chart
variable (H : Chart R K P)
def lift : Raw R →+* Poly K :=
  eval₂Hom (MvPolynomial.map H.e) (C ∘ pack P.x P.y)
def L : Subring (Poly K) := H.lift.range
def rats : Subring K := ratiosOf H.L
@[simp] lemma lift_C (p : Poly R) : H.lift (C p)=MvPolynomial.map H.e p :=
  eval₂Hom_C _ _ _
@[simp] lemma lift_X (v : Idx) : H.lift (X v)=C (pack P.x P.y v) := eval₂Hom_X' _ _ _
lemma vel (v : Idx) : X v∈H.L := ⟨C (X v),by rw [lift_C,map_X]⟩
lemma pos (v : Idx) : C (pack P.x P.y v)∈H.L := ⟨X v,H.lift_X v⟩

lemma constant {a} (ha : a∈P.base) : C a∈H.L := by
  rw [←H.base] at ha
  obtain ⟨z,rfl⟩ := ha
  exact ⟨C (C z),by rw [lift_C,map_C]⟩

lemma holds : Holds P H.rats where
  field := ratios_field _
  sub := fun _ ha => into_scaled H.L (H.constant ha)
  hx i := into_scaled H.L (H.pos (Sum.inl i))
  hy i := into_scaled H.L (H.pos (Sum.inr i))

lemma induction_L (T : Subring (Poly K)) (constants : ∀ a ∈ P.base, C a∈T)
    (position : ∀ v, C (pack P.x P.y v)∈T)
    (velocity : ∀ v, X v∈T) : H.L ≤ T := by
  rintro _ ⟨p,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [lift_C]
    induction r using MvPolynomial.induction_on with
    | C a =>
      rw [map_C]
      exact constants _ (by rw [←H.base];exact ⟨a,rfl⟩)
    | add f g hf hg => rw [map_add];exact T.add_mem hf hg
    | mul_X f i hf => rw [map_mul,map_X];exact T.mul_mem hf (velocity i)
  | add p q hp hq => rw [map_add];exact T.add_mem hp hq
  | mul_X p i hp => rw [map_mul,lift_X];exact T.mul_mem hp (position i)

lemma represented {D : Poly K → Poly K} (d : Free D P.x P.y)
    (dc : ∀ t ∈ P.base, D (C t)=0) : Represented D H.rats := by
  intro F inst ψ J jet
  have v (l) : J.atPair (ψ (X l)) 0 := by simpa [d.vel] using jet (X l)
  have a : H.L ≤ J.ratios.comap ψ := by
    apply H.induction_L
    · intro t ht
      exact J.fixed_ratio (by simpa [dc t ht] using jet (C t))
    · intro l
      cases l with
      | inl i => exact J.shift_ratio (by simpa [d.posX,pack,left] using jet (C (P.x i))) (v (Sum.inl i))
      | inr i => exact J.shift_ratio (by simpa [d.posY,pack,right] using jet (C (P.y i))) (v (Sum.inr i))
    · exact fun i => J.fixed_ratio (v i)
  rintro x ⟨b,nb,hb,bx⟩
  have r : ψ (C b*C x) ∈ J.ratios := a bx
  have n := (map_ne_zero_iff (ψ.comp C) (ψ.comp C).injective).mpr nb
  have n' : ψ (C b)≠0 := n
  rw [map_mul] at r
  simpa only [inv_mul_cancel_left₀ n'] using
    J.ratios.mul_mem (J.ratio_inv (show ψ (C b)∈J.ratios from a hb)) r

lemma independent [CharZero K] {D : Poly K → Poly K} (d : Free D P.x P.y)
    (dc : ∀ t ∈ P.base, D (C t)=0) : Independent P H.rats :=
  ambient_independent d H.holds (H.represented d dc)

lemma of_rigid [CharZero K] (s : Independent P H.rats) {p : Poly K}
    (hp : Rigid P p) : p∈scaled H.L :=
  coefficients_in (fun i => into_scaled H.L (H.vel i))
    (fun j => fixed_field H.holds s (hp.coeffs j))

lemma rigid {p : Poly K} (hp : p∈H.L) : Rigid P p := by
  intro σ s
  let T : Subring (Poly K) :=
    { carrier := {q | MvPolynomial.map σ q=q}
      zero_mem' := map_zero _
      one_mem' := map_one _
      add_mem' := by
        intro a b ha hb
        exact (map_add _ _ _).trans (congrArg₂ (·+·) ha hb)
      mul_mem' := by
        intro a b ha hb
        exact (map_mul _ _ _).trans (congrArg₂ (·*·) ha hb)
      neg_mem' := by intro a ha; exact (map_neg _ _).trans (congrArg Neg.neg ha) }
  have ht : H.L ≤ T := by
    apply H.induction_L
    · intro a ha
      exact (map_C σ _).trans (congrArg _ (s.base a ha))
    · intro i
      cases i with
      | inl i => exact (map_C σ _).trans (congrArg _ (congrFun s.pos i))
      | inr i => exact (map_C σ _).trans (congrArg _ (congrFun s.other i))
    · exact map_X σ
  exact ht hp

end Chart

theorem sign_clearing [CharZero K] (H : Chart R K P)
    {D : Poly K → Poly K} (d : Free D P.x P.y) (dc : ∀ t ∈ P.base, D (C t)=0)
    {f : Poly K} (nf : f≠0) (stable : f ∣ D f) :
    ∃ b : K, b≠0 ∧ C b*f∈H.L := by
  obtain ⟨a,na,fix⟩ := free_sign_normal d dc nf stable
  obtain ⟨c,nc,_,e⟩ := H.of_rigid (H.independent d dc) (show Rigid P _ from fix)
  exact ⟨c*a⁻¹,mul_ne_zero nc (inv_ne_zero na),by rw [map_mul,mul_assoc];exact e⟩
#print axioms sign_clearing
end
end Three
