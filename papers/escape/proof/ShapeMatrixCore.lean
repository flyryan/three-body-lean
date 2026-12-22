import ShapeMatrixRows

/-! Regularity of the weighted force matrix in the logarithmic clock. -/
namespace Three.ShapeMatrix
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


lemma Fixed.force (g : Clock H s) (o : Fixed H k u v b h L) (u₀ : At g (s/z^3) 0) :
    Core g (lowerMass h b u v) (upperMass h v) L
      (leftX k u v b h s z) (leftY v h L s z) (rightX k u v b h L s z) (rightY u v k b h s z) := by
  obtain ⟨a₁,a₂⟩:=o.masses g.law
  have u₁:=Umbilic.killDiv g.law o.cv o.ch
  have u₂:=Umbilic.killDiv g.law (a:=b*v) (by rw [prodD g.law,o.cb,o.cv,zero_mul,mul_zero,add_zero]) o.ch
  have u₃:=Umbilic.killDiv g.law (a:=L*v) (by rw [prodD g.law,o.cL,o.cv,zero_mul,mul_zero,add_zero]) o.ch
  have u₄:=Umbilic.killDiv g.law (a:=b*(k+v/h)) (by
    simp only [prodD g.law,g.law.add,o.cb,o.ck,u₁,zero_mul,mul_zero,add_zero]) o.cL
  refine ⟨ShapeRadical.close g ?_ ?_ ?_ u₀,ShapeRadical.close g ?_ g.law.zero ?_ u₀,
    ShapeRadical.close g ?_ g.law.zero ?_ u₀,
    ShapeRadical.close g (Umbilic.killDiv g.law a₁ o.cL) (Umbilic.killDiv g.law ?_ o.cL) ?_ u₀⟩ <;>
    simp only [prodD g.law,g.law.add,g.law.neg,g.law.sub,a₁,a₂,o.ck,o.cu,o.cL,o.cb,
      u₁,u₂,u₃,u₄,mul_zero,zero_mul,add_zero,sub_zero,neg_zero]

omit [CharZero E] in
lemma Fixed.parameters (o : Fixed D k u v b h L) (m : Law D) (nonzero : L≠0)
    (gap : L^2-1≠0) (ok : lead (lowerMass h b u v) (upperMass h v) L≠0) :
    Parameters D k (lowerMass h b u v) (upperMass h v) L :=
  ⟨o.ck,(o.masses m).1,(o.masses m).2,o.cL,nonzero,gap,ok⟩

end
end Three.ShapeMatrix
