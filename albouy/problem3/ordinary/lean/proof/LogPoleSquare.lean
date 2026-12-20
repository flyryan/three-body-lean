import LogPoleBranch

/-! A nonunit reduced parameter cannot be a square in the field obtained by inverting it. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {E : Type*} [Field E] {D : E → E} {S T : Subring E}
  {u v x y f a b c z t : E}
open SquareClasses


lemma square_member (a : u∈S) (r : Reduced S u) (j : u≠0)
    (h : Clears S u x) (l : x*x∈S) : x∈S := by
  obtain ⟨m,k⟩ := h
  induction m with
  | zero => rwa [pow_zero,one_mul] at k
  | succ m ih =>
    rw [pow_succ',mul_assoc] at k
    apply ih
    exact reduced_step r j k 2 ⟨_,S.mul_mem a (S.mul_mem (S.pow_mem a (2*m)) l),by
      rw [mul_comm 2 m,pow_mul]
      ring⟩

lemma nonsquare (a : u∈S) (r : Reduced S u) (j : u≠0)
    (n : u⁻¹∉S) (h : Clears S u x) (l : x*x=u) : False := by
  have b := square_member a r j h (l.symm ▸ a)
  obtain ⟨y,c,e⟩ := r b 2 ⟨1,S.one_mem,by rw [pow_two,l,mul_one]⟩
  have v : u*(y*y)=1 := by
    apply mul_left_cancel₀ j
    rw [mul_one]
    linear_combination l - (x+u*y)*e
  exact n ((inv_eq_of_mul_eq_one_right v).symm ▸ S.mul_mem c c)

lemma contract_root (p : t*t∈S) (n : Separate S t) (j : u∈S) (a : u≠0)
    (h : x∈S) (k : Multiple (root S t p) u x) : Multiple S u x := by
  obtain ⟨_,⟨b,f,c,l,rfl⟩,e⟩ := k
  have u₁ := n.coeff h S.zero_mem (S.mul_mem j f) (S.mul_mem j l) (by linear_combination e)
  have v : c=0 := (mul_eq_zero.mp u₁.2.symm).resolve_left a
  exact ⟨b,f,by simpa only [v,zero_mul,add_zero] using e⟩

end
end Three.LogPole
