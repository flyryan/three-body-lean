import PlaneRatios

namespace Three.ZPlane.Body
noncomputable section
open Polynomial
variable {k K : Type*} [Field k] [Field K] [CharZero K]
  {P : Body K} {ι : k →+* K} {D : K[X] → K[X]} {p : K[X]}

omit [CharZero K] in
lemma scale (d : Law D) (st : p∣D p) {a : K} (n : a≠0) : C a*p∣D (C a*p) := by
  obtain ⟨r,e⟩ := st
  refine ⟨C a⁻¹*D (C a)+r,?_⟩
  rw [prodD d,e]
  have inv : (C a : K[X])*C a⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ n,map_one]
  linear_combination -p*D (C a)*inv

abbrev Cart (k : Type*) [Field k] := MvPolynomial (Fin 4) k

lemma Flow.monic (M : P.Model ι.range) (d : P.Flow ι.range D)
    (m : p.Monic) (st : p∣D p) : ∀ i, p.coeff i∈M.cart := by
  intro i
  apply M.fixed
  intro σ s
  have a := eq_of_monic_of_dvd_of_natDegree_le m (m.map σ) (d.fixed M s st)
    (natDegree_map σ).le
  rw [←coeff_map,a]

lemma Flow.primitive [NormalizedGCDMonoid (Cart k)] (M : P.Model ι.range)
    (d : P.Flow ι.range D) (n : p≠0) (st : p∣D p) :
    ∃ (a : K) (f : (Cart k)[X]), a≠0 ∧ f.IsPrimitive ∧
      Polynomial.map (P.table ι) f=C a*p := by
  have b : p.leadingCoeff⁻¹≠0 := inv_ne_zero (leadingCoeff_ne_zero.mpr n)
  have m : (C p.leadingCoeff⁻¹*p).Monic := by rw [mul_comm];exact monic_mul_leadingCoeff_inv n
  have h := d.monic M m (scale d.law st b)
  obtain ⟨a,f,na,pr,e⟩ := fraction.clear M.table_injective m.ne_zero h
  refine ⟨a*p.leadingCoeff⁻¹,f,mul_ne_zero na b,pr,?_⟩
  rw [e,map_mul,mul_assoc]

end
end Three.ZPlane.Body
