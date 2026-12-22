import ExitFlipFinal

/-! Separate a distinguished inverse cube by signed projection. -/
namespace Three.ExitForce
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K} {R : Type} [Field R] [Algebra R E]


omit [CharZero E] in
lemma join (l : Law D) (p : admits D r u) (q : admits D r v) : admits D r (u+v) := by
  obtain ⟨x,e⟩:=p
  obtain ⟨y,g⟩:=q
  exact ⟨x+y,by rw [l.add,mul_add,e,g]⟩

omit [CharZero E] in
lemma transport (l : Law D) (σ : E ≃ₐ[R] E) (k : ∀ x,σ (D x)=D (σ x))
    (m : σ (r^2)=r^2) (p : admits D r u) : admits D r (σ u) := by
  obtain ⟨x,e⟩:=p
  have y:=congrArg σ e
  rw [map_mul,map_pow,k] at y
  rw [map_pow] at m
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ m with a|a
  · rw [a] at y
    exact ⟨_,y⟩
  refine ⟨-σ x,?_⟩
  rw [a] at y
  rw [l.neg,←y]
  ring

omit [CharZero E] in
lemma opposed (l : Law D) (k : ∀ (σ : E ≃ₐ[R] E) x,σ (D x)=D (σ x))
    (m : ∀ σ : E ≃ₐ[R] E, σ (r^2)=r^2)
    (b : ∀ σ : E ≃ₐ[R] E, σ u=u)
    (d : ∃ σ : E ≃ₐ[R] E, σ v= -v)
    (e : ∃ σ : E ≃ₐ[R] E, σ w= -w)
    (f : ∀ σ : E ≃ₐ[R] E, σ w=w ∨ σ w= -w)
    (p : admits D r (u+v+w)) :
    admits D r (4*u) := by
  obtain ⟨σ,s⟩:=d
  have a:=transport l σ (k σ) (m σ) p
  rw [map_add,map_add,b,s] at a
  have h:=join l p a
  rcases f σ with q|q
  · rw [q] at h
    obtain ⟨τ,t⟩:=e
    have g : admits D r (2*u+2*w):=by convert h using 1;ring
    have z:=transport l τ (k τ) (m τ) g
    rw [map_add,map_mul,map_mul,map_ofNat,b,t] at z
    convert join l g z using 1
    ring
  rw [q] at h
  convert join l h h using 1
  ring

end
end Three.ExitForce
