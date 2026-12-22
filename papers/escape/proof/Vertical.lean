import Phase
/-! Vertical prime divisors and the effect of arbitrary velocities. -/
namespace Three
noncomputable section
open MvPolynomial

section Vertical
variable {B : Type*} [CommRing B] {I : Ideal (Poly B)}

lemma coeff_kernel (J : Ideal B) (p : Poly B) :
    p∈RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk J)) ↔
    ∀ m, p.coeff m ∈ J := by
  rw [RingHom.mem_ker,MvPolynomial.ext_iff]
  simp [coeff_map,Ideal.Quotient.eq_zero_iff_mem]

lemma vertical_coefficients (div : Divisor I) {b : B} (nb : b≠0) (v : C b ∈ I) :
    ∀ p ∈ I, ∀ m, C (p.coeff m) ∈ I := by
  let J := I.comap (C : B →+* Poly B)
  let : I.IsPrime := div.prime
  let : J.IsPrime := Ideal.comap_isPrime _ _
  let L : Ideal (Poly B) := RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk J))
  have lp : L.IsPrime := RingHom.ker_isPrime _
  have ln : ∃ t ∈ L, t≠0 := by
    refine ⟨C b,?_,C_ne_zero.mpr nb⟩
    apply RingHom.mem_ker.mpr
    rw [map_C,Ideal.Quotient.eq_zero_iff_mem.mpr (show b∈J from v),map_zero]
  have le : L ≤ I := by
    intro p hp
    have h := (coeff_kernel J p).mp hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro m _
    rw [monomial_eq]
    exact I.mul_mem_right _ (show C (p.coeff m)∈I from h m)
  intro p hp m
  exact (coeff_kernel J p).mp (div.minimal L lp ln le hp) m

lemma vertical_eval (div : Divisor I) {b : B} (nb : b≠0) (v : C b ∈ I)
    {p : Poly B} (hp : p ∈ I) (y : Idx → B) : C (eval y p)∈I := by
  rw [p.as_sum,map_sum,map_sum]
  apply Ideal.sum_mem
  intro m _
  rw [eval_monomial,map_mul]
  exact I.mul_mem_right _ (vertical_coefficients div nb v p hp m)

lemma eval_map_subtype {K : Type*} [Field K] {T : Subring K}
    (p : Poly T) (v : Idx → T) :
    ((eval v p:T):K)=eval (T.subtype ∘ v) (embed T p) := by
  change T.subtype (eval v p)=_
  induction p using MvPolynomial.induction_on with
  | C r => rw [eval_C,embed,map_C,eval_C]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,eval_X]
    simp [embed]
end Vertical

lemma no_partial {R : Type*} [Field R] [CharZero R] {p : Poly R}
    (h : ∀ i, pderiv i p=0) : p=C (p.coeff 0) := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m=0
  · simp [hm]
  have ex : ∃ i, m i≠0 := by
    by_contra! e
    exact hm (Finsupp.ext e)
  obtain ⟨i,ne⟩ := ex
  have le : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
  let d := m-Finsupp.single i 1
  have e : d+Finsupp.single i 1=m := tsub_add_cancel_of_le le
  have a := congrArg (fun q : Poly R => q.coeff d) (h i)
  simp only [coeff_pderiv,e] at a
  have nz : (d i:R)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero (d i))
  have z := (mul_eq_zero.mp (show p.coeff m*((d i:R)+1)=0 by simpa using a)).resolve_right nz
  simpa [coeff_C,hm,Ne.symm hm] using z

variable {R K : Type*} [Field R] [Field K] {P : Cover K}
    {D : Poly K → Poly K} {B : Subring K} {I : Ideal (Poly B)}

def dvect (B : Type*) [Zero B] [One B] (i : Idx) : Idx → B :=
  fun j => if j=i then 1 else 0

lemma diff_at (H : Chart R K P) (d : Free D P.x P.y)
    (dc : ∀ t ∈ P.base, D (C t)=0) (p : Poly R) (i : Idx) :
    eval (dvect K i) (D (C (H.atQ p)))=H.atQ (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [pderiv_C,map_zero,Chart.atQ,eval₂Hom_C,H.baseKilled dc,map_zero]
  | add p q hp hq =>
    rw [map_add,map_add,d.rule.add,map_add,map_add,map_add,hp,hq]
  | mul_X p j hp =>
    have step : eval (dvect K i) (D (C (H.atQ (X j))))=H.atQ (pderiv i (X j)) := by
      have e : H.atQ (X j)=pack P.x P.y j := eval₂Hom_X' _ _ _
      rw [e,Chart.step d,eval_X]
      by_cases ne : j=i
      · subst j; simp [dvect]
      · simp [pderiv_X_of_ne ne,dvect,ne]
    rw [map_mul,map_mul,prodD d.rule,map_add,map_mul,map_mul,hp,step,pderiv_mul,
      map_add,map_mul,map_mul,eval_C,eval_C]

lemma vertical_partial (H : Chart R K P) (d : Free D P.x P.y)
    (dc : ∀ t ∈ P.base, D (C t)=0) {A : Idx → K}
    (div : Divisor I) (tan : Tangent I (motion D A))
    {b : B} (nb : b≠0) (v : C b∈I) {p : Poly R} (e : H.atQ p = (b:K))
    (i : Idx) : ∃ r : B, C r∈I ∧ H.atQ (pderiv i p)=(r:K) := by
  obtain ⟨q,mq,eq⟩ := tan _ v
  have ee : embed B q=D (C (b:K)) := by simpa [embed,motion_C] using eq
  refine ⟨_,vertical_eval div nb v mq (dvect B i),?_⟩
  have dv : B.subtype ∘ dvect B i = dvect K i := by
    funext j
    by_cases h : j=i <;> simp [dvect,h]
  rw [eval_map_subtype,dv,ee,←e,diff_at H d dc]

end
end Three
