import LineConjugatesMeans

/-! Take the same conjugate of the three variables in both equations. -/
namespace Three.LineConjugates
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K R E : Type*} [Field K] [Field R] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


variable [Algebra R E] {a b c : K}

omit [CharZero K] [CharZero E] in
theorem image (σ : E ≃ₐ[R] E)
    {f g : E} (p : σ f=f) (q : σ g=g) (v : ∀ x, σ (D x)=D (σ x))
    (r : LineValue.System D x A B f g) :
    LineValue.System D (σ x) (σ A) (σ B) f g := by
  have e : σ (ratio D x)=ratio D (σ x) := by rw [ratio,ratio,map_div₀,v]
  refine ⟨(map_ne_zero σ).mpr r.gap,?_,?_,?_⟩
  · rw [r.factor,map_mul,e]
  · rw [←v,r.first,map_add,map_mul,q,p,e]
  · rw [←v,r.second,map_sub,map_mul,map_ofNat,q]

omit [CharZero K] in
theorem conjugate [FiniteDimensional R E] (base : Base R j) (m : Param i s j)
    (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0)
    (r : LineValue.System D x A B (LineBalance.first (i a) (i b) (i c) s)
      (turn (i a) (i b) (i c) s)) (σ : E ≃ₐ[R] E) :
    LineValue.System D (σ x) (σ A) (σ B) (LineBalance.first (i a) (i b) (i c) s)
      (turn (i a) (i b) (i c) s) := by
  have z : σ s=s := base.fixed _ ⟨_,m.var⟩
  have u (k) : σ (i k)=i k := base.fixed _ ⟨_,m.base k⟩
  apply image σ _ _ (commute base m l d f σ) r
  all_goals
    simp [turn,LineBalance.first,LineBalance.second,Δ,z,u]

end
end Three.LineConjugates
