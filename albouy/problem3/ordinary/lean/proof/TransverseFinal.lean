import TransverseRing

/-! Every Cartesian prime has a transverse constant-slope line, with any finite exclusions. -/
namespace Three.Transverse
noncomputable section
open ZPlane ZPlane.Body
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D A B F : K → K}
    {x r y d z u : K}
variable (M : P.Model ι.range)
include M


open Polynomial

theorem transverse (h : Prime p) {G : K[X]} (w : G≠0) :
    ∃ z∈ι.range, G.eval z≠0 ∧ ∃ D, P.Ray z D ∧ (∀ v∈ι.range, D v=0) ∧
      ∃ a, D (P.table ι p)=P.table ι a ∧ ¬p∣a := by
  obtain ⟨z,v,u,D,l,b,q⟩ := found M h w
  obtain ⟨a,e⟩ := preserves l b v _ ⟨p,rfl⟩
  refine ⟨z,v,u,D,l,b,a,e.symm,?_⟩
  rintro ⟨t,rfl⟩
  apply q
  apply finite.log l.law (x:=P.table ι p) (y:=P.table ι t)
    (finite_polynomial l b ⟨p,rfl⟩) (finite_polynomial l b ⟨t,rfl⟩)
  exact e.symm.trans (map_mul _ _ _)

end
end Three.Transverse
