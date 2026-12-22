import FreedomUnivariate

/-! Every separate coordinate equation survives in the generic
fibre. Six such equations characterize the largest relative height. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open MvPolynomial Restriction
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {P : Ideal Cartesian}

lemma transfer (p : P.IsPrime) {i} (g : constrains P i) : restricts (fibre P) i := by
  have := base_prime p
  let a := algebraMap (reduced P) (FieldAt P)
  obtain ⟨u,n,b⟩ := g
  have c := (faithful p).mpr b
  rw [Polynomial.hom_eval₂,Polynomial.hom_eval₂,fibreIn,MvPolynomial.algebraMap_def,
    reduceBy,map_X,map_X] at c
  have e :
      (MvPolynomial.map (σ:=Idx) a).comp
        ((MvPolynomial.map (Ideal.Quotient.mk (base P))).comp C)=
      (C.comp a).comp (Ideal.Quotient.mk (base P)) := by
    apply RingHom.ext
    intro t
    rw [RingHom.comp_apply,RingHom.comp_apply,map_C,map_C];rfl
  rw [e] at c
  refine ⟨(u.map (Ideal.Quotient.mk (base P))).map a,?_,?_⟩
  · exact fun z => n (Polynomial.map_injective a (IsFractionRing.injective _ _)
      (z.trans (Polynomial.map_zero a).symm))
  rw [Polynomial.eval₂_map,Polynomial.eval₂_map]
  exact c

lemma count (p : P.IsPrime) (s : Finset Idx) (h : ∀ i∈s, constrains P i) :
    (base P).height+s.card≤P.height := by
  have := base_prime p
  let : CharZero (FieldAt P) := cut_char (Ideal.Quotient.mk (base P))
    (algebraMap (reduced P) (FieldAt P))
  rw [exact_height p]
  exact add_le_add_right (many (prime p) s (fun i w => transfer p (h i w))) _

theorem iff_constraints (p : P.IsPrime) :
    P.height=(base P).height+6 ↔ ∀ i, constrains P i := by
  refine ⟨fun h => eliminate p h.ge,fun h => le_antisymm (upper p) ?_⟩
  simpa [Idx] using count p Finset.univ (fun i _ => h i)

end
end Three.RealPhase.Data.Freedom
