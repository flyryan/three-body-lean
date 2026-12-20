import Signs
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! From a free invariant polynomial to coefficientwise descent, with
arbitrary multiplicities. -/
namespace Three
noncomputable section
open MvPolynomial

section D
variable {A : Type*} [CommRing A] {D : A → A}
abbrev Law (D : A → A) := Rule (RingHom.id A) D

lemma prodD (d : Law D) (a b : A) : D (a*b)=D a*b+a*D b := d.mul _ _

lemma powerD (d : Law D) (p : A) (n : ℕ) :
    D (p^(n+1))=(n+1:A)*p^n*D p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p (n+1),prodD d,ih,pow_succ,Nat.cast_succ]
    ring

lemma stable_rest [IsDomain A] (d : Law D) {p a : A}
    (np : p≠0) (hp : p ∣ D p) (stable : p*a ∣ D (p*a)) : a ∣ D a := by
  obtain ⟨r,er⟩ := hp
  obtain ⟨s,es⟩ := stable
  rw [prodD d,er] at es
  refine ⟨s-r,?_⟩
  apply mul_left_cancel₀ np
  linear_combination es

lemma stable_factor [IsDomain A] [WfDvdMonoid A] [Algebra ℚ A] (d : Law D)
    {p f : A} (hp : Prime p) (nf : f≠0) (div : p ∣ f) (stable : f ∣ D f) :
    p ∣ D p := by
  let m := FiniteMultiplicity.of_prime_left hp nf
  obtain ⟨r,e,nr⟩ := m.exists_eq_pow_mul_and_not_dvd
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((multiplicity_ne_zero m).mpr div)
  rw [hn] at e
  obtain ⟨s,es⟩ := stable
  rw [e,prodD d,powerD d,pow_succ p n] at es
  have eq : (n+1:A) * (D p*r) = p*(r*s-D r) := by
    apply mul_left_cancel₀ (pow_ne_zero n hp.ne_zero)
    linear_combination es
  have dvd : p ∣ (n+1:A) * (D p*r) := ⟨_,eq⟩
  have ni : ¬p ∣ (n+1:A) := by
    have u : IsUnit (n+1:A) := by
      have v : IsUnit (n+1:ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
      simpa using v.map (algebraMap ℚ A)
    exact fun bad => hp.not_isUnit (isUnit_of_dvd_unit bad u)
  exact (hp.dvd_or_dvd ((hp.dvd_or_dvd dvd).resolve_left ni)).resolve_right nr

lemma stable_map [IsDomain A] [UniqueFactorizationMonoid A] [Algebra ℚ A] (d : Law D)
    {S : A →+* A} (prime : ∀ p, Prime p → p ∣ D p → p ∣ S p)
    (f : A) : f ∣ D f → f ∣ S f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ a ha => exact fun _ => ha.dvd
  | h₃ a p na hp ih =>
    intro stable
    have t := stable_factor d hp (mul_ne_zero hp.ne_zero na) (dvd_mul_right _ _) stable
    rw [map_mul]
    exact mul_dvd_mul (prime p hp t) (ih (stable_rest d hp.ne_zero t stable))
end D

variable {K : Type*} [Field K]

lemma normal_fixed {σ : K →+* K} {f : Poly K} (nf : f≠0)
    (dvd : f ∣ MvPolynomial.map σ f) {j : Idx →₀ ℕ} (nj : f.coeff j ≠ 0) :
    MvPolynomial.map σ (C (f.coeff j)⁻¹*f)=C (f.coeff j)⁻¹*f := by
  obtain ⟨r,e⟩ := dvd
  have nr : r≠0 := by
    intro r0
    apply nf
    apply MvPolynomial.map_injective σ σ.injective
    rw [e,r0,mul_zero,map_zero]
  have le := totalDegree_le_of_support_subset (support_map_subset σ f)
  rw [e,totalDegree_mul_of_isDomain nf nr] at le
  have ce := totalDegree_eq_zero_iff_eq_C.mp (show r.totalDegree=0 by omega)
  rw [ce,mul_comm] at e
  have eq := congrArg (fun p : Poly K => p.coeff j) e
  simp only [coeff_map,coeff_C_mul] at eq
  have sn := (map_ne_zero_iff σ σ.injective).mpr nj
  have scale : (σ (f.coeff j))⁻¹*r.coeff 0=(f.coeff j)⁻¹ := by
    field_simp
    exact eq.symm
  rw [map_mul,map_C,map_inv₀,e,←mul_assoc,←map_mul,scale]

theorem free_sign_normal [CharZero K] {P : Cover K} {D : Poly K → Poly K}
    (d : Free D P.x P.y) (dc : ∀ t ∈ P.base, D (C t)=0)
    {f : Poly K} (nf : f ≠ 0) (stable : f ∣ D f) :
    ∃ c : K, c ≠ 0 ∧ ∀ σ : K →+* K, Fixes P σ →
      MvPolynomial.map σ (C c⁻¹*f)=C c⁻¹*f := by
  obtain ⟨j,hj⟩ := exists_coeff_ne_zero nf
  refine ⟨f.coeff j,hj,?_⟩
  intro σ s
  have dvd : f ∣ MvPolynomial.map σ f :=
    stable_map d.rule (fun _ p t => free_prime_fixed d dc p t s) f stable
  exact normal_fixed nf dvd hj

#print axioms free_sign_normal
end
end Three
