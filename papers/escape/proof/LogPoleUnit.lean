import LogPoleSquare

/-! An odd pole at a reduced branch cannot be the square of a rational function. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {E : Type*} [Field E] {D : E → E} {S T : Subring E}
  {u v x y f a b c z t : E}
open SquareClasses


lemma divide_branch (p : t*t∈S) (h : Separate S t)
    (i : u∈S) (e : Multiple (root S t p) t u) : Multiple S (t*t) u := by
  obtain ⟨_,⟨x,k,y,l,rfl⟩,j⟩ := e
  have c := h.coeff i S.zero_mem (S.mul_mem p l) k (by linear_combination j)
  exact ⟨y,l,by simpa using c.1⟩

lemma simple_pole (a : u∈S) (r : Reduced S u) (j : u≠0)
    (h : Clears S u x) (l : u*(x*x)∈S) : Multiple S u (u*(x*x)) := by
  have b : (u*x)*(u*x)∈S := by
    rw [show u*x*(u*x)=u*(u*(x*x)) by ring]
    exact S.mul_mem a l
  obtain ⟨m,k⟩ := h
  have e : Clears S u (u*x) := ⟨m,by rw [mul_left_comm];exact S.mul_mem a k⟩
  have y := square_member a r j e b
  have t : x∈S := reduced_step r j y 2 ⟨_,l,by ring⟩
  exact ⟨_,S.mul_mem t t,rfl⟩

lemma independent_after (k : ∀ x∈S, x≠0 → Clears S (t*t) x⁻¹) (p : t*t∈S)
    (r : Reduced S (t*t)) (n : (t*t)⁻¹∉S) (q : t≠0) :
    Separate S t := by
  intro a i b j e
  by_contra h
  apply nonsquare p r (mul_ne_zero q q) n _ rfl
  have z : t= -a*b⁻¹ := by
    apply mul_right_cancel₀ h
    rw [inv_mul_cancel_right₀ h]
    linear_combination e
  obtain ⟨m,v⟩ := k b j h
  exact ⟨m,by rw [show (t*t)^m*t=(t*t)^m*(-a*b⁻¹) from congrArg ((t*t)^m * ·) z,mul_left_comm];exact S.mul_mem (S.neg_mem i) v⟩

end
end Three.LogPole
