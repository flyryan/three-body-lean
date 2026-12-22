import ShapeRadicalBasic

/-! Two regular contributions and the unique singular pair. -/
namespace Three.ShapeRadical
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}


lemma close (g : Clock H s) (ha : H a=0) (hb : H b=0) (hd : H d=0)
    (z₀ : At g (s/z^3) 0) :
    Close g (a/s^3+b+d/z^3) a := by
  refine ⟨ha,s*b+d*(s/z^3),?_,?_⟩
  · simpa only [zero_mul,mul_zero,add_zero] using
      ((At.origin g).mul (.const g hb)).add ((At.const g hd).mul z₀)
  rw [mul_add,mul_add,mul_div_cancel₀ _ (pow_ne_zero _ g.nz)]
  ring

lemma scalars (g : Clock H s) (ha : H a=0) (hb : H b=0) (hd : H d=0)
    (hp : H p=0) (hq : H q=0) (hz : z^2=p+q*s^2)
    (hn : z≠0) (p₀ : p≠0) :
    Close g (a/s^3+b+d/z^3) a := close g ha hb hd (small g hp hq hz hn p₀)

end
end Three.ShapeRadical
