import RightSheetFinal

/-! A common expansion for the forces on the two branches of the conic. -/
namespace Three.RightFactor
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E}


/-- B is the positive normalized mass at the second tip. The functions A,y,i,o
measure respectively the correction to the diagonal difference, the torque,
the lower off-diagonal entry and the second diagonal entry. -/
structure Feed (H : E → E) (t a b e d B S n A y i o : E) : Prop where
  clk : Clock H t
  base : H B=0
  nz : S≠0
  rate : H S=n*S
  gap : a-d=1+S*A
  off : b= -B+S*(y-i)
  cross : e=t^2*(S*i)
  low : d= -1+S*o

structure Parts (H : E → E) (a d B S n A y i C f₁ q₁ u q : E) : Prop where
  gap : a-d≠0
  torque : C≠0
  base : C= -B+S*y
  first : 2*(a-d)*f₁= -(y+B*A)
  second : C*q₁=n*y+H y-2*i
  radial : u=B/2+S*f₁
  drift : q=1+S*q₁

lemma parts [CharZero E] (p : a-d≠0) (l : -B+S*y≠0) (H : E → E) (n A i : E) :
    ∃ C f₁ q₁ u q, Parts H a d B S n A y i C f₁ q₁ u q := by
  let f₁:= -(y+B*A)/(2*(a-d))
  let q₁:=(n*y+H y-2*i)/(-B+S*y)
  exact ⟨_,f₁,q₁,_,_,p,l,rfl,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) p),
    mul_div_cancel₀ _ l,rfl,rfl⟩

end
end Three.RightFactor
