import LogPoleRoot

/-! A quadratic extension by a unit preserves a reduced divisor away from two. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {E : Type*} [Field E] {D : E → E} {S T : Subring E}
  {u v x y f a b c z t : E}
open SquareClasses


lemma Multiple.times (k : Multiple S u a) (h : b∈S) : Multiple S u (a*b) := by
  obtain ⟨x,k,rfl⟩ := k
  exact ⟨_,S.mul_mem k h,mul_assoc _ _ _⟩

lemma Multiple.minus (k : Multiple S u a) (h : Multiple S u b) :
    Multiple S u (a-b) := by
  obtain ⟨x,k,rfl⟩ := k
  obtain ⟨y,l,rfl⟩ := h
  exact ⟨_,S.sub_mem k l,(mul_sub _ _ _).symm⟩

lemma Multiple.erase (k : Multiple S u (a*b)) (h : b⁻¹∈S) (n : b≠0) :
    Multiple S u a := by
  simpa only [mul_inv_cancel_right₀ n] using k.times h

lemma contractions (a₀ : a∈S) (b₀ : b∈S) (z : x∈S) (m : x⁻¹∈S) (n : x≠0)
    (r : Reduced S u) (v : Multiple S u (a*a+b*b*x)) (w : Multiple S u (a*b)) :
    Multiple S u a ∧ Multiple S u b := by
  have q : Multiple S u (a^4) := by
    have h := (v.times (S.mul_mem a₀ a₀)).minus
      (w.times (S.mul_mem (S.mul_mem a₀ b₀) z))
    convert h using 1
    ring
  have j := r a₀ 4 q
  have k : Multiple S u (b*b*x) := by
    simpa only [add_sub_cancel_left] using v.minus (j.times a₀)
  exact ⟨j,r b₀ 2 (by rw [pow_two];exact k.erase m n)⟩

end
end Three.LogPole
