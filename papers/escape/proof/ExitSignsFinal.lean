import ExitSignsFix

/-! Flip a single isolated edge while fixing both of the other roots, repeated or not. -/
namespace Three.ExitSigns
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip ExitForce
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


variable {R : Type} [Field R] [Algebra R E] [FiniteDimensional R E] [IsGalois R E]

omit [CharZero E] in
theorem independent (base : Base R j) (m : Param i s j)
    (p : single a b c d e f)
    (q : r^2=normSq s (i a) (i b))
    (u : x^2=normSq s (i c) (i d))
    (v : y^2=normSq s (i e) (i f))
    (n : x≠0) (o : y≠0) : ∃ σ : E ≃ₐ[R] E,σ r= -r ∧ σ x=x ∧ σ y=y := by
  have w:=lone m p q
  obtain ⟨α,l,t,h,k⟩:=p
  have hx : x^2∈j.fieldRange := u.symm ▸ basic m c d
  have hy : y^2∈j.fieldRange := v.symm ▸ basic m e f
  refine keep_two n o (signed base hx) (signed base hy)
    (change base w (q.symm ▸ basic m a b))
    (flip base m ⟨α,l,t,h⟩ q u n) (flip base m ⟨α,l,t,k⟩ q v o) ?_
  apply change base
  · refine nonsquare (t:=sqLine e f * sqLine c d) m l t ?_ q ?_ (mul_ne_zero o n)
    · simpa only [eval_mul,sqLine,eval_add,eval_X,eval_pow,eval_C] using mul_ne_zero k h
    · rw [mul_pow,v,u,map_mul,ExitFlip.parameter m,ExitFlip.parameter m]
  · rw [div_pow,mul_pow,q]
    exact j.fieldRange.div_mem (basic m a b) (j.fieldRange.mul_mem hy hx)

end
end Three.ExitSigns
