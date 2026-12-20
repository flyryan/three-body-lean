import DivisorSeparation

/-! A vanished side factor is the parameter times a unit. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}


def Same (R : Subring K) (x y : K) : Prop := ∃ u∈R, u≠0 ∧ u⁻¹∈R ∧ y=x*u

lemma Same.times (b : Same R x y) (n : z≠0) (k : z∈R) (l : z⁻¹∈R) : Same R x (y*z) := by
  obtain ⟨v,m,d,h,rfl⟩ := b
  exact ⟨_,R.mul_mem m k,mul_ne_zero d n,by rw [mul_inv];exact R.mul_mem h l,mul_assoc _ _ _⟩

lemma Same.parameter (v : Same R x y) (w : Branch.Parameter R x) : Branch.Parameter R y := by
  obtain ⟨_,a,b,c,k⟩ := v
  exact w.times a b c k

lemma Same.clear (v : Same R x y) (k : LogPole.Clears R x u) : LogPole.Clears R y u := by
  obtain ⟨_,a,_,_,h⟩ := v
  exact Branch.over (m:=1) ⟨_,a,by rw [pow_one,h]⟩ le_rfl k

lemma Same.down (v : Same R x y) (l : R≤T) (k : y*u∈T) : x*u∈T := by
  obtain ⟨a,_,n,m,h⟩ := v
  rw [h,mul_right_comm] at k
  simpa only [mul_inv_cancel_right₀ n] using T.mul_mem k (l m)

lemma Low.same (s : Low ι v x) (t : Function.Injective (eval₂Hom ι v))
    (h : Prime p) (n : x≠0) (r : x⁻¹∉ringAt ι v h) :
    Same (ringAt ι v h) (eval₂Hom ι v p) x := by
  obtain ⟨u,m,l⟩ := s.form t h n r
  exact ⟨_,value _ _ h ⟨u,rfl⟩,(map_ne_zero_iff _ ι.injective).mpr m,
    by rw [←map_inv₀];exact value _ _ h ⟨u⁻¹,rfl⟩,l⟩

end
end Three.Divisor
