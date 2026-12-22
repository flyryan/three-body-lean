import ShapeForceFinal

/-! Either branch of the remaining side has the same bounded inverse-cube error. -/
namespace Three.ShapeRadical
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}


lemma rate (g : Clock H s) (hp : H p=0) (hq : H q=0) (hz : z^2=p+q*s^2) :
    z*H z=q*s^2 := by
  have u:=congrArg H hz
  rw [powerD g.law z 1,g.law.add,prodD g.law,powerD g.law s 1,hp,hq,g.moves] at u
  norm_num at u
  linear_combination u/2

omit [CharZero E] in
lemma cube_rate (g : Clock H s) (hn : z≠0) (u : z*H z=q*s^2) :
    H (s/z^3)=s/z^3*(1-3*q*s^2/z^2) := by
  have w:=congrArg H (div_mul_cancel₀ s (pow_ne_zero 3 hn))
  rw [prodD g.law,powerD g.law z 2,g.moves] at w
  norm_num at w
  apply mul_right_cancel₀ (pow_ne_zero 3 hn)
  rw [eq_sub_of_add_eq w]
  field_simp
  linear_combination -3*s*u

lemma small (g : Clock H s) (hp : H p=0) (hq : H q=0) (hz : z^2=p+q*s^2)
    (hn : z≠0) (p₀ : p≠0) : At g (s/z^3) 0 := by
  have b : at0 g (s^2) 0 := by simpa using (at0.origin g).pow 2
  have l : at0 g (z^2) p := by
    rw [hz]
    simpa only [mul_zero,add_zero] using (at0.const g hp).add ((at0.const g hq).mul b)
  have j : at0 g 3 3 := by simpa using at0.nat g 3
  refine At.root ?_ ((at0.const g g.law.one).sub (((j.mul (at0.const g hq)).mul b).div l p₀))
    (cube_rate g hn (rate g hp hq hz))
  rw [div_pow,pow_right_comm]
  simpa only [zero_div] using b.div (l.pow 3) (pow_ne_zero 3 p₀)

end
end Three.ShapeRadical
