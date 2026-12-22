import SpaceGravityForces

/-! The inverse-square coefficients give exactly the common expansion at zero. -/
namespace Three.SpaceGravity
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceLead RatioForces
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


lemma balance (n : L≠0) (m : u+v≠0) :
    center L*(lead u v L/(u+v))-skew L*((v*L-u/L)/(u+v))=1 := by
  unfold center lead skew
  field_simp
  ring

lemma limit (p₀ : Parameters H k u v L) (g : Clock H s) (m : u+v≠0)
    (t : s^2+2*L*c=1+L^2) (v₁ : H (eta L s)=2*eta L s) :
    Start g (eta L s) c (scaled s (u+v) (bb v L s+ee u L s))
      (scaled s (u+v) (bb v L s-ee u L s))
      (scaled s (u+v) (aa k u v s+dd k u v L s))
      (scaled s (u+v) (aa k u v s-dd k u v L s))
      (skew L) (center L) (lead u v L/(u+v)) ((v*L-u/L)/(u+v)) := by
  have o : Step g (eta L s) :=
    ⟨(p₀.angle g t).2,div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ g.nz)) p₀.nz,v₁⟩
  obtain ⟨i,j⟩:=off p₀ g m
  obtain ⟨a,b⟩:=diagonal p₀ g m
  have z:=shape g p₀ t
  refine ⟨o,z,i,j,a,?_,balance p₀.nz m,center_square p₀.nz,div_ne_zero p₀.positive m,p₀.gap⟩
  apply (b.add (j.mul z o)).congr rfl
  · have l:=offset_formula (u:=u) (v:=v) p₀.nz
    rw [div_mul_eq_mul_div,←add_div,←mul_div_assoc,skew,←offset,←l]
    ring
  ring

end
end Three.SpaceGravity
