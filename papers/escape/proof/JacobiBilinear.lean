import JacobiSpeed

/-! Horizontal kinetic terms and the first two components of shape acceleration. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {x y u w : V E} {s : E} {D : E → E}

lemma diagonal (l : x ×₃ u+y ×₃ w=0) :
    size x y*(u ⋆₃ u-w ⋆₃ w)=2*(x ⋆₃ u+y ⋆₃ w)*(x ⋆₃ u-y ⋆₃ w)-
      size u w*(x ⋆₃ x-y ⋆₃ y) := by
  have b : (x ×₃ u) ⋆₃ (x ×₃ u)=(y ×₃ w) ⋆₃ (y ×₃ w) := by
    rw [eq_neg_of_add_eq_zero_left l]
    simp [dot3]
  rw [cross_sq,cross_sq] at b
  unfold size
  linear_combination 2*b

lemma mixed (l : x ×₃ u+y ×₃ w=0) :
    size x y*(u ⋆₃ w)=(x ⋆₃ u+y ⋆₃ w)*(x ⋆₃ w+y ⋆₃ u)-size u w*(x ⋆₃ y) := by
  have b : (x ×₃ u+y ×₃ w) ⋆₃ (x ×₃ w+y ×₃ u)=0 := by rw [l,zero_dot]
  simp only [add_dot,dot_add,lagrange,dot_comm u x,dot_comm u y,dot_comm w x,
    dot_comm w y,dot_comm y x,dot_comm w u] at b
  unfold size
  linear_combination b

lemma acc₁ (d : Law D) (l : x ×₃ (D ∘ x)+y ×₃ (D ∘ y)=0)
    (s : E) (n : size x y≠0) :
    (D ∘ (D ∘ shape x y s)) 0=
      D (size x y)/size x y*(D ∘ shape x y s) 0-
      2*size (D ∘ x) (D ∘ y)/size x y*shape x y s 0+
      2*(x ⋆₃ (D ∘ (D ∘ x))-y ⋆₃ (D ∘ (D ∘ y))) := by
  change D ((D ∘ shape x y s) 0)=_
  rw [first d,prodD d,dif_two d,d.sub,dif_dot d,dif_dot d,rate d,
    show shape x y s 0=x ⋆₃ x-y ⋆₃ y from rfl]
  apply mul_left_cancel₀ n
  conv_rhs =>
    rw [mul_add,mul_sub,←mul_assoc (size x y) (_/_),←mul_assoc (size x y) (_/_),
      mul_div_cancel₀ _ n,mul_div_cancel₀ _ n]
  linear_combination 2*diagonal l

lemma acc₂ (d : Law D) (l : x ×₃ (D ∘ x)+y ×₃ (D ∘ y)=0)
    (s : E) (n : size x y≠0) :
    (D ∘ (D ∘ shape x y s)) 1=
      D (size x y)/size x y*(D ∘ shape x y s) 1-
      2*size (D ∘ x) (D ∘ y)/size x y*shape x y s 1+
      2*(x ⋆₃ (D ∘ (D ∘ y))+y ⋆₃ (D ∘ (D ∘ x))) := by
  change D ((D ∘ shape x y s) 1)=_
  rw [second d,prodD d,dif_two d,d.add,dif_dot d,dif_dot d,rate d,
    show shape x y s 1=2*(x ⋆₃ y) from rfl,dot_comm (D ∘ y) (D ∘ x)]
  apply mul_left_cancel₀ n
  conv_rhs =>
    rw [mul_add,mul_sub,←mul_assoc (size x y) (_/_),←mul_assoc (size x y) (_/_),
      mul_div_cancel₀ _ n,mul_div_cancel₀ _ n]
  linear_combination 4*mixed l

end
end Three.Jacobi
