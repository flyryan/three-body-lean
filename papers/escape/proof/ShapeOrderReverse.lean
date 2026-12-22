import ShapeFlatFinal

/-! Move the common vertex to the other endpoint of the single edge. -/
namespace Three.ShapeOrder
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton ShapeMatrix ShapeEdges ShapeRigid ShapeFlat
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


omit [CharZero E] in
lemma reverse (m : Edges D k u v r l w X Y V₁ V₂) (l₀ : l≠0) :
    Edges D u k v r w l (-X) (Y-X) (-V₁) (V₂-V₁) := by
  obtain ⟨p₁,p₂,p₃⟩:=m.constant
  have da (a:V E) : D ∘ (-a)= -(D ∘ a) := funext fun _=>m.law.neg _
  have ds (a b : V E) : D ∘ (a-b)= (D ∘ a)-(D ∘ b) := funext fun _=>m.law.sub _ _
  refine ⟨m.law,⟨p₂,p₁,p₃⟩,m.rx,l₀,?_,m.zz,?_,?_,?_,?_,?_⟩
  · rw [show (-X) ⋆₃ (-X)=X ⋆₃ X by simp [dot3],m.xx]
  · rw [show Y-X- -X=Y by abel,m.yy]
  · rw [da,m.dx]
  · rw [ds,m.dx,m.dy]
  · rw [da,m.du]
    funext i
    simp only [acc,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
    ring
  rw [ds,m.du,m.dp]
  funext i
  simp only [acc,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
  ring

end
end Three.ShapeOrder
