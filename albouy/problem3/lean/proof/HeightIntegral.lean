import SharpGap
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Height comparison. Incomparability and going down identify the
heights of individual primes. Lying over then handles arbitrary ideals. -/
namespace Three
noncomputable section
variable (R : Type) {B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B]
lemma integral_strict : StrictMono (PrimeSpectrum.comap (algebraMap R B)) := by
  intro P Q h
  have := P.isPrime
  exact Ideal.IsIntegral.under_lt_under (R:=R) (show P.asIdeal<Q.asIdeal from h)

variable [Algebra.HasGoingDown R B]
lemma integral_prime_height (P : Ideal B) [P.IsPrime] : (P.under R).height=P.height := by
  let f := PrimeSpectrum.comap (algebraMap R B)
  let p : PrimeSpectrum B := ⟨P,inferInstance⟩
  rw [show (P.under R).height=Order.height (f p) from (f p).height_eq_orderHeight,
    show P.height=Order.height p from p.height_eq_orderHeight]
  symm
  apply Order.height_eq_of_strictMono f (integral_strict R)
  intro q r e
  have : q.asIdeal.IsPrime := q.isPrime
  have : r.asIdeal.IsPrime := r.isPrime
  obtain ⟨Q,k,i,l⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
    (p:=r.asIdeal) q.asIdeal e
  have eq : f ⟨Q,i⟩=r := PrimeSpectrum.ext (Q.over_def r.asIdeal).symm
  refine ⟨⟨Q,i⟩,lt_of_le_of_ne k ?_,eq⟩
  intro v
  rw [v] at eq
  exact e.ne eq.symm

lemma integral_height (I : Ideal B) : (I.under R).height=I.height := by
  apply le_antisymm
  · rw [I.height_eq_inf_minimalPrimes]
    refine le_iInf₂ (fun P p => ?_)
    have := p.1.1
    rw [←integral_prime_height R P]
    exact Ideal.height_mono (Ideal.comap_mono p.1.2)
  rw [(I.under R).height_eq_inf_minimalPrimes]
  refine le_iInf₂ (fun q k => ?_)
  have := k.1.1
  obtain ⟨P,sub,h,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q I k.1.2
  rw [←e,integral_prime_height R P]
  exact Ideal.height_mono sub

#print axioms integral_height
end
end Three
