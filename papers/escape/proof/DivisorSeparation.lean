import DivisorPerp

/-! At most one side can fail the unit test at a prime. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable [CharZero K] (M : P.Model ι.range) (h : Prime p)
include M h


lemma partner₁ (l : (P.ξ i)⁻¹∉ringAt ι P.cols h) : (P.η i)⁻¹∈ringAt ι P.cols h := by
  obtain ⟨D,d,k,x,r,y,a⟩ := M.free 0 0 (P.a i) (P.b i)
  apply (xi M i).cut (eta M i) M.table_injective h (M.good.nx i) l d k
  · rw [ξ,d.add,prodD d,prodD d,k _ (M.a i),k _ (M.b i),x,r];ring
  · rw [η,d.add,prodD d,prodD d,k _ (M.a i),k _ (M.b i),y,a]
    convert M.dot i i using 1
    unfold dot;ring

lemma partner₂ (l : (P.η i)⁻¹∉ringAt ι P.cols h) : (P.ξ i)⁻¹∈ringAt ι P.cols h := by
  by_contra n
  exact l (partner₁ M h n)

lemma separate (l : (P.q i)⁻¹∉ringAt ι P.cols h) :
    (∀ j, j≠i → (P.q j)⁻¹∈ringAt ι P.cols h) ∧
    (P.Jξ i)⁻¹∈ringAt ι P.cols h ∧ (P.Jη i)⁻¹∈ringAt ι P.cols h := by
  obtain ⟨D,d,k,a,b,c,g,s,t⟩ := turn M i
  have m : ∀ {x}, Low ι P.cols x → D x≠0 → x⁻¹∈ringAt ι P.cols h := by
    by_cases u : (P.ξ i)⁻¹∈ringAt ι P.cols h
    · have v : (P.η i)⁻¹∉ringAt ι P.cols h := by
        intro r
        apply l
        rw [M.sq,mul_inv]
        exact Subring.mul_mem _ u r
      exact fun n => (eta M i).cut n M.table_injective h (M.good.ny i) v d k b
    · exact fun n => (xi M i).cut n M.table_injective h (M.good.nx i) u d k a
  refine ⟨?_,m (perp₁ M i) s,m (perp₂ M i) t⟩
  intro j v
  rw [M.sq,mul_inv]
  exact Subring.mul_mem _ (m (xi M j) (c j v)) (m (eta M j) (g j v))

lemma above_xy : above P (ringAt ι P.cols h) := by
  by_cases v : P.x⁻¹∈ringAt ι P.cols h
  · exact Or.inr ⟨M.good.xx,v⟩
  obtain ⟨D,d,k,x,r,_,_⟩ := M.free 0 1 0 0
  have a : D P.r≠0 := by rw [r];exact one_ne_zero
  have u : Low ι P.cols P.x := col ι P.cols 0
  have w : Low ι P.cols P.r := col ι P.cols 1
  exact Or.inl ⟨fun l => a (by rw [l,d.zero]),u.cut w M.table_injective h M.good.xx v d k x a⟩

end
end Three.Divisor
