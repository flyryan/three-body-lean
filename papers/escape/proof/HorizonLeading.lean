import HorizonExpansion

/-! A polynomial in a pole cannot remain regular unless its positive powers vanish. -/
namespace Three.Horizon
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable {H : Subring K} {a b : K} {m n : ℕ}


lemma vanish (h : H≤R) (v : ∀ y∈H, y⁻¹∈R)
    (j : x⁻¹∈R) (k : x∉R) (w : expansion H x n y) (l : x*y∈R) : y=0 := by
  have g {y : K} (b : y∈H) (m : x*y∈R) : y=0 := by
    by_contra e
    apply k
    simpa only [mul_inv_cancel_right₀ e] using R.mul_mem m (v _ b)
  induction n generalizing y with
  | zero => exact g w l
  | succ n ih =>
    obtain ⟨c,b,z,a,rfl⟩ := w
    have r : x≠0 := fun e => k (e.symm ▸ R.zero_mem)
    have t := R.mul_mem j l
    rw [inv_mul_cancel_left₀ r] at t
    have u := R.sub_mem t (h b)
    rw [add_sub_cancel_left] at u
    apply g _ l
    rwa [ih a u,mul_zero,add_zero]

lemma powers (h : ι.range≤H) (s : ∀ i, x⁻¹*v i∈H) (nz : x≠0)
    (p : MvPolynomial (Fin 4) k) :
    ∃ a∈ι.range, ∃ n z, expansion H x n z ∧ eval₂Hom ι v p=a+x*z := by
  induction p using MvPolynomial.induction_on with
  | C u => exact ⟨_,⟨u,rfl⟩,0,0,H.zero_mem,by rw [eval₂Hom_C,mul_zero,add_zero]⟩
  | add f g r t =>
    obtain ⟨a,b,n,y,m,e⟩ := r
    obtain ⟨c,l,u,z,j,w⟩ := t
    exact ⟨_,ι.range.add_mem b l,max n u,_,
      plus (extend_to m (le_max_left _ _)) (extend_to j (le_max_right _ _)),
      by rw [map_add,e,w];ring⟩
  | mul_X p i q =>
    obtain ⟨a,b,n,y,r,e⟩ := q
    refine ⟨0,ι.range.zero_mem,n+1,_,times (show expansion H x (n+1) (eval₂Hom ι v p)
      from ⟨a,h b,y,r,e⟩) (s i),?_⟩
    rw [map_mul,eval₂Hom_X',zero_add,mul_left_comm x, mul_inv_cancel_left₀ nz]

end
end Three.Horizon
