import ShapeMatchFinal

/-! All four scaled accelerations have a constant part and an error smaller than the square of the side. -/
namespace Three.ShapeForce
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}


def Close (g : Clock H s) (a a₀ : E) :=
  H a₀=0 ∧ ∃ f, At g f 0 ∧ s^3*a=a₀+s^2*f

omit [CharZero E] in
lemma Close.add (h : Close g₀ a a₀) (k : Close g₀ b b₀) :
    Close g₀ (a+b) (a₀+b₀) := by
  obtain ⟨u,x,v,r⟩:=h
  obtain ⟨i,y,t,l⟩:=k
  exact ⟨by rw [g₀.law.add,u,i,zero_add],x+y,by simpa only [add_zero] using v.add t,
    by rw [mul_add,r,l]; ring⟩

omit [CharZero E] in
lemma Close.sub (h : Close g₀ a a₀) (k : Close g₀ b b₀) :
    Close g₀ (a-b) (a₀-b₀) := by
  obtain ⟨u,x,v,r⟩:=h
  obtain ⟨i,y,t,l⟩:=k
  exact ⟨by rw [g₀.law.sub,u,i,sub_zero],x-y,by simpa only [sub_zero] using v.sub t,
    by rw [mul_sub,r,l]; ring⟩

omit [CharZero E] in
lemma Close.toLead (h : Close g₀ a a₀) (m₀ : m≠0) (l₀ : L≠0)
    (k : H m=0) (v : H L=0) :
    Lead g₀ (eta L s) (SpaceGravity.scaled s m a) (a₀/m) 0 := by
  obtain ⟨q,w,j,t⟩:=h
  refine ⟨Umbilic.killDiv g₀.law q k,-L*w/m,?_,?_⟩
  · have r:H (-L)=0:=by rw [g₀.law.neg,v,neg_zero]
    simpa only [mul_zero,zero_div] using ((At.const g₀ r).mul j).div (At.const g₀ k) m₀
  rw [SpaceGravity.scaled,t,eta]
  field_simp

structure Core (g : Clock H s) (u v L a b e d : E) : Prop where
  left : Close g a (-v)
  right : Close g d (-u)
  up : Close g b (v*L)
  down : Close g e (u/L)

end
end Three.ShapeForce
