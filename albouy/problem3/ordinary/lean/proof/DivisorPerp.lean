import DivisorEdges

/-! An infinitesimal shift along the perpendicular to one fixed side. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable (M : P.Model ι.range)
include M


lemma turn (i : Fin 3) :
    ∃ D : K → K, Law D ∧ (∀ a∈ι.range, D a=0) ∧
      D (P.ξ i)=0 ∧ D (P.η i)=0 ∧
      (∀ j, j≠i → D (P.ξ j)≠0) ∧ (∀ j, j≠i → D (P.η j)≠0) ∧
      D (P.Jξ i)≠0 ∧ D (P.Jη i)≠0 := by
  obtain ⟨D,d,k,x,r,y,a⟩ := M.free (P.b i) (-P.a i) (P.b i) (-P.a i)
  have u (j) : D (P.ξ j)=P.det j i := by
    rw [ξ,d.add,prodD d,prodD d,k _ (M.a j),k _ (M.b j),x,r,det]
    ring
  have v (j) : D (P.η j)=P.det j i := by
    rw [η,d.add,prodD d,prodD d,k _ (M.a j),k _ (M.b j),y,a,det]
    ring
  refine ⟨D,d,k,by rw [u,det];ring,by rw [v,det];ring,
    fun j l => (u j).symm ▸ M.det j i l,fun j l => (v j).symm ▸ M.det j i l,?_,?_⟩
  · rw [Jξ,d.sub,prodD d,prodD d,k _ (M.a i),k _ (M.b i),x,r]
    convert neg_ne_zero.mpr (M.dot i i) using 1
    unfold dot;ring
  · rw [Jη,d.sub,prodD d,prodD d,k _ (M.a i),k _ (M.b i),y,a]
    convert neg_ne_zero.mpr (M.dot i i) using 1
    unfold dot;ring

end
end Three.Divisor
