import LogPoleSimple

/-! Radical reduction for both a simple branch point and nonvanishing radicands. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {E : Type*} [Field E] {D : E → E} {S T : Subring E}
  {u v x y f a b c z t : E}
open SquareClasses


lemma ramify (p : t*t∈S) (r : Reduced S (t*t)) (h : Separate S t) :
    Reduced (root S t p) t := by
  apply reduce_square
  rintro _ ⟨a,i,b,j,rfl⟩ ⟨_,⟨c,k,x,l,rfl⟩,e⟩
  have q := h.coeff (S.add_mem (S.mul_mem i i) (S.mul_mem (S.mul_mem j j) p))
    (S.add_mem (S.mul_mem i j) (S.mul_mem i j)) (S.mul_mem p l) k
    (by linear_combination e)
  have m : Multiple S (t*t) (a^2) := ⟨_,S.sub_mem l (S.mul_mem j j),by linear_combination q.1⟩
  obtain ⟨d,s,u⟩ := r i 2 m
  exact ⟨b+d*t,⟨b,j,d,s,rfl⟩,by rw [u];ring⟩

lemma unramified [CharZero E] (p : t*t∈S) (r : Reduced S u) (k : u∈S)
    (h : Separate S t) (c : (2:E)⁻¹∈S) (n : t≠0) (l : (t*t)⁻¹∈S) :
    Reduced (root S t p) u := by
  apply reduce_square
  rintro _ ⟨a,i,b,j,rfl⟩ ⟨_,⟨v,z,x,m,rfl⟩,e⟩
  have q := h.coeff (S.add_mem (S.mul_mem i i) (S.mul_mem (S.mul_mem j j) p))
    (S.add_mem (S.mul_mem i j) (S.mul_mem i j)) (S.mul_mem k z) (S.mul_mem k m)
    (by linear_combination e)
  have v₁ : Multiple S u (a*b*2) := ⟨x,m,by linear_combination q.2⟩
  obtain ⟨⟨b₁,w,y⟩,⟨b₂,o,g⟩⟩ := contractions i j p l (mul_ne_zero n n)
    r ⟨v,z,q.1⟩ (v₁.erase c (by norm_num))
  exact ⟨b₁+b₂*t,⟨b₁,w,b₂,o,rfl⟩,by rw [y,g];ring⟩

end
end Three.LogPole
