import DivisorSigns

/-! Each side has an actual prime in the four polynomial coordinates. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial


variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable [CharZero K] (M : P.Model ι.range)
include M

omit [CharZero K] in
lemma edge_polynomial (i) :
    ∃ a : MvPolynomial (Fin 4) k, a≠0 ∧ ¬IsUnit a ∧ P.table ι a=P.ξ i := by
  obtain ⟨s,h⟩ := M.a i
  obtain ⟨t,j⟩ := M.b i
  let a : MvPolynomial (Fin 4) k := C s*X 0+C t*X 1
  have z : P.table ι a=P.ξ i := by
    simp only [a,table,map_add,map_mul,eval₂Hom_C,eval₂Hom_X',h,j]
    rfl
  refine ⟨a,?_,?_,z⟩
  · intro e
    rw [e,map_zero] at z
    exact M.good.nx i z.symm
  · intro e
    have v := (e.map (eval (fun _ => (0:k)))).ne_zero
    simp [a] at v

lemma occurs (i : Fin 3) :
    ∃ p : MvPolynomial (Fin 4) k, ∃ h : Prime p, (P.q i)⁻¹∉ringAt ι P.cols h := by
  obtain ⟨a,n,v,h⟩ := edge_polynomial M i
  obtain ⟨p,g,b,c⟩ := WfDvdMonoid.exists_irreducible_factor v n
  have z := UniqueFactorizationMonoid.irreducible_iff_prime.mp g
  refine ⟨p,z,?_⟩
  intro w
  apply (parameter M z).no w (mul_ne_zero (M.good.nr i) (M.good.nr i))
  refine ⟨_,Subring.mul_mem _ (Locus.image _ _ b) ((eta M i).mem z),?_⟩
  rw [M.sq,←h,c,map_mul,mul_assoc]
  rfl

end
end Three.Divisor
