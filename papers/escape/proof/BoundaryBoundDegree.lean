import RateFamiliesFinal

/-! Uniformly bounded degree for a specialized equation that remains nonzero. -/
namespace Three.BoundaryBound
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryFocus
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


def cover (f z : MvPolynomial ι R) (I : Ideal R) (N : ℕ) : Prop :=
  ∀ (φ : R →+* ℝ), I≤RingHom.ker φ → ∃ p : Polynomial ℝ,
    p≠0 ∧ p.natDegree≤N ∧
    ∀ y∈closure (values φ f z), p.eval y=0 ∨ y∈interior (closure (values φ f z))

variable [IsNoetherianRing R]

theorem cap (f z : MvPolynomial ι R) (I : Ideal R) :
    ∃ N : ℕ, cover f z I N := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases e : I=⊤
    · refine ⟨0,fun φ k=>?_⟩
      have a : (1:R)∈I := by rw [e]; trivial
      exact (one_ne_zero ((map_one φ).symm.trans (k a))).elim
    obtain ⟨p,⟨j,b⟩,c⟩:=BoundaryQuotient.relative I e f z
    let J := I ⊔ Ideal.span ({p.coeff j} : Set R)
    have g : I<J := by
      refine lt_of_le_not_ge le_sup_left ?_
      intro h
      have t : Ideal.span ({p.coeff j} : Set R)≤J := le_sup_right
      exact b (h (t (Ideal.subset_span (Set.mem_singleton (p.coeff j)))))
    obtain ⟨N,k⟩:=ih J g
    refine ⟨max N p.natDegree,fun φ v=>?_⟩
    by_cases r : φ (p.coeff j)=0
    · have l : J≤RingHom.ker φ :=
        sup_le v (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr r))
      obtain ⟨q,a,d,u⟩:=k φ l
      exact ⟨q,a,d.trans (le_max_left _ _),u⟩
    have y : p.map φ≠0 := by
      intro h
      apply r
      rw [←Polynomial.coeff_map,h,Polynomial.coeff_zero]
    refine ⟨_,y,Polynomial.natDegree_map_le.trans (le_max_right _ _),?_⟩
    intro t a
    rw [Polynomial.eval_map]
    exact c φ v t a

end
end Three.BoundaryBound
