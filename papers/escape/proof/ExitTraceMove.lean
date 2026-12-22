import ExitDoubleFinal

/-! Primitive derivatives and their images under constant scaling and conjugation. -/
namespace Three.ExitTrace
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitHermite
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}


def made (D : E → E) (z : E) := ∃ u, D u=z

omit [CharZero E] in
lemma made.add (l : Law D) (p : made D x) (q : made D y) : made D (x+y) := by
  obtain ⟨a,rfl⟩:=p
  obtain ⟨b,rfl⟩:=q
  exact ⟨_,l.add a b⟩

omit [CharZero E] in
lemma made.sub (l : Law D) (p : made D x) (q : made D y) : made D (x-y) := by
  obtain ⟨a,rfl⟩:=p
  obtain ⟨b,rfl⟩:=q
  exact ⟨_,l.sub a b⟩

omit [CharZero E] in
lemma made.mul (l : Law D) (p : made D x) (k : D y=0) : made D (y*x) := by
  obtain ⟨a,rfl⟩:=p
  exact ⟨y*a,by rw [prodD l,k,zero_mul,zero_add]⟩

omit [CharZero E] in
lemma made.cancel (l : Law D) (p : made D (y*x)) (k : D y=0) (n : y≠0) : made D x := by
  have h : D (y⁻¹)=0 := by rw [LineResidue.inv l n,k];ring
  simpa only [inv_mul_cancel_left₀ n] using p.mul l h

omit [CharZero E] in
lemma made.base (l : Law D) (d : D s=1) (k : D y=0) : made D y :=
  ⟨y*s,by rw [prodD l,k,d,zero_mul,zero_add,mul_one]⟩

variable [Algebra R E] [FiniteDimensional R E]

omit [CharZero K] in
lemma made.move (g : Base R j) (p : Param i s j) (l : Law D) (d : D s=1)
    (f : ∀ a,D (i a)=0) (σ : E ≃ₐ[R] E) (u : made D x) : made D (σ x) := by
  obtain ⟨x₀,rfl⟩:=u
  exact ⟨_,(LineConjugates.commute g p l d f σ x₀).symm⟩

end
end Three.ExitTrace
