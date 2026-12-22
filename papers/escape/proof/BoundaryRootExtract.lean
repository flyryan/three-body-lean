import BoundaryRootCenters

/-! Extract a nonzero polynomial over the original coefficient ring. -/
namespace Three.BoundaryRoot
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryFocus
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


variable {p : Polynomial (Polynomial R)}

lemma drop (hp : p≠0) :
    ∃ q : Polynomial R,q≠0 ∧ ∀ (φ : R →+* ℝ) (y : ℝ),
      {c | read (read φ c) y p=0}.Infinite → read φ y q=0 := by
  let u := exchange p
  refine ⟨u.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr (exchange_ne hp),?_⟩
  intro φ y h
  have z : u.map (read φ y)=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply h.mono
    intro c k
    change Polynomial.eval c _ = 0
    rw [←Polynomial.eval₂_eq_eval_map]
    change read (read φ y) c (exchange p)=0
    rw [reverse_read]
    exact k
  have e := congrArg (fun w:Polynomial ℝ=>w.coeff u.natDegree) z
  simpa only [Polynomial.coeff_map,Polynomial.coeff_zero,Polynomial.coeff_natDegree] using e

end
end Three.BoundaryRoot
