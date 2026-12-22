import ShapeOrderReverse

/-! All positive weights except the single right-angle case. -/
namespace Three.ShapeOrder
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton ShapeMatrix ShapeEdges ShapeRigid ShapeFlat
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


theorem weighted_orders [LinearOrder E] [IsStrictOrderedRing E]
    (m : Edges D k u v r l w X Y V₁ V₂) (k₀ : 0<k) (u₀ : 0<u) (v₀ : 0<v)
    (r₀ : 0<r) (l₀ : 0<l) (w₀ : 0<w) (j : ℝ →+* E) (fix : ∀ a,D (j a)=0)
    {b f : ℝ} (b₀ : 0<b) (f₀ : 0<f) (n : f≠1 ∨ b≠1)
    (q : l^2+j b*w^2=j f*r^2) : D (l/r)=0 ∧ D (w/r)=0 := by
  by_cases a : f=1
  · subst f
    have k : j b≠0:=(Jacobi.positive j b₀).ne'
    have p : w^2+j (1/b)*l^2=j (1/b)*r^2 := by
      rw [map_div₀,map_one]
      rw [map_one,one_mul] at q
      field_simp
      linear_combination q
    have z : 1/b≠1 := fun z=>(n.resolve_left (not_ne_iff.mpr rfl))
      ((div_eq_one_iff_eq b₀.ne').mp z).symm
    exact (weighted (reverse m l₀.ne') k₀ v₀ r₀ w₀ l₀ j fix
      (one_div_pos.mpr b₀) (one_div_pos.mpr b₀) z p).symm
  exact weighted m u₀ v₀ r₀ l₀ w₀ j fix b₀ f₀ a q

end
end Three.ShapeOrder
