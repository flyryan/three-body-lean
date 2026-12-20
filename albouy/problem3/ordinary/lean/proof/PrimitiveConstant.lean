import PrimitiveRoot

/-! A rational antiderivative of the sign part forces a constant numerator. -/
namespace Three.Primitive
noncomputable section
open ZPlane ZPlane.Body Charted Divisor Parity Polynomial
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D : K → K} {F : K[X] → K[X]}
    {G H : K[X]} {x y z u : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}
variable (M : P.Model ι.range)
include M


theorem constant (s : Branch.Roots M.cart P.ρ σ)
    (e : Coefficient P ι.range x) (a : HasIntegral P ι.range (part σ i x)) :
    Parity.component P σ i x∈ι.range := by
  apply Parity.criterion M s e
  intro p h n
  obtain ⟨z,w,D,l,b,⟨g,r,t⟩,y,k⟩ := transverse M a h
  obtain ⟨u,c,j⟩ := select M l b s w k
  refine ⟨D,P.ρ i*u,rate P D i,g,l.law,?_,r,t,j,regular M l b w h n,
    cartesian l.law (M.good.nr i) c⟩
  intro v
  obtain ⟨o,d⟩ := Transverse.preserves l b w _ ⟨v,rfl⟩
  rw [←d]
  exact Locus.image _ _ o

end
end Three.Primitive
