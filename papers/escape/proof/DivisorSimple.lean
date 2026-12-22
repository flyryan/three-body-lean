import DivisorAssociate

/-! Every prime divisor of a squared distance has multiplicity one and belongs to only one side. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable [CharZero K] (M : P.Model ι.range) (h : Prime p)
include M h


omit [CharZero K] in
lemma side (i) : P.q i∈ringAt ι P.cols h := by
  rw [M.sq]
  exact Subring.mul_mem _ ((xi M i).mem h) ((eta M i).mem h)

lemma simple (r : (P.q i)⁻¹∉ringAt ι P.cols h) :
    Same (ringAt ι P.cols h) (P.table ι p) (P.q i) := by
  rw [M.sq,mul_inv] at r
  rw [M.sq]
  by_cases l : (P.ξ i)⁻¹∈ringAt ι P.cols h
  · have b : (P.η i)⁻¹∉ringAt ι P.cols h := fun s => r (Subring.mul_mem _ l s)
    rw [mul_comm]
    exact ((eta M i).same M.table_injective h (M.good.ny i) b).times
      (M.good.nx i) ((xi M i).mem h) l
  · exact ((xi M i).same M.table_injective h (M.good.nx i) l).times
      (M.good.ny i) ((eta M i).mem h) (partner₁ M h l)

lemma branch (r : (P.q i)⁻¹∉ringAt ι P.cols h) : AtRoot (ringAt ι P.cols h) P.ρ i :=
  ⟨side M h,M.good.nr,(separate M h r).1⟩

lemma split_prime :
    UnitsAt (ringAt ι P.cols h) P.ρ ∨
      ∃ i, AtRoot (ringAt ι P.cols h) P.ρ i ∧
        Same (ringAt ι P.cols h) (P.table ι p) (P.q i) := by
  by_cases v : ∀ i, (P.q i)⁻¹∈ringAt ι P.cols h
  · exact Or.inl ⟨side M h,M.good.nr,v⟩
  · push Not at v
    obtain ⟨i,r⟩ := v
    exact Or.inr ⟨i,branch M h r,simple M h r⟩

lemma geometry : Geometry P ι.range (ringAt ι P.cols h) :=
  ⟨fun _ m => value _ _ h m,fun i => (col ι P.cols i).mem h,
    prime_source M.table_injective h⟩

end
end Three.Divisor
