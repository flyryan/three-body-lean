import SpaceTempoFrame

/-! The change of speed fixes the derivative of the acceleration multiplier. -/
namespace Three.SpaceTempo
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}


omit [CharZero E] in
lemma drift (g : Clock H s) (n : r≠0) (t : σ≠0)
    (v : H r=r*ρ) (w : H σ=σ*(W-2*ρ)) (k : H p=0) :
    H (gravity r s σ p)=(ρ-2*W-3)*gravity r s σ p := by
  have h:=congrArg H (gravity_eq (p:=p) n g.nz t)
  rw [prodD g.law,prodD g.law (r^3*s^3),prodD g.law (r^3),powerD g.law r,
    powerD g.law s,powerD g.law σ,v,w,k,g.moves] at h
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 n) (pow_ne_zero 3 g.nz))
    (pow_ne_zero 2 t))
  norm_num at h
  linear_combination h

omit [CharZero E] in
lemma construct (l₀ : Law H) (g : Clock H s)
    (r₀ : r≠0) (y : H c=η) (u : H η=2*η) (e : η≠0)
    (m₀ : p≠0) (k₀ : H p=0) (b : σ≠0) (f₀ : ∀ t,D t=σ*H t) :
    Frame D H r σ (H r/r) (stretch H r σ) (gravity r s σ p) c η := by
  have v:H r=r*(H r/r):=(mul_div_cancel₀ _ r₀).symm
  have w:H σ=σ*(stretch H r σ-2*(H r/r)):=by
    rw [stretch,add_sub_cancel_left,mul_div_cancel₀ _ b]
  refine ⟨l₀,r₀,b,?_,f₀,y,u,e,v,w,drift g r₀ b v w k₀⟩
  exact div_ne_zero m₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ r₀)
    (pow_ne_zero _ g.nz)) (pow_ne_zero _ b))

end
end Three.SpaceTempo
