import ShapeFlatNorm

/-! Pass the real weight parameters to an arbitrary ordered differential field. -/
namespace Three.ShapeFlat
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton ShapeMatrix ShapeEdges ShapeRigid
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}
  [LinearOrder E] [IsStrictOrderedRing E]


theorem weighted (m : Edges D k u v r l w X Y V₁ V₂) (u₀ : 0<u) (v₀ : 0<v)
    (r₀ : 0<r) (l₀ : 0<l) (w₀ : 0<w) (j : ℝ →+* E) (fix : ∀ a,D (j a)=0)
    {b f : ℝ} (b₀ : 0<b) (f₀ : 0<f) (n : f≠1)
    (q : l^2+j b*w^2=j f*r^2) : D (l/r)=0 ∧ D (w/r)=0 := by
  have r₁:=Jacobi.positive j b₀
  have z₁ : j f≠1:=fun i=>n (j.injective (by rw [i,map_one]))
  have p : j ((1+b)*f-b) = (1+j b)*j f-j b := by
    rw [map_sub,map_mul,map_add,map_one]
  by_cases w₂ : 0<(1+b)*f-b
  · have sq : (j (Real.sqrt ((1+b)*f-b)))^2=(1+j b)*j f-j b := by
      rw [← map_pow,Real.sq_sqrt w₂.le,p]
    exact ratios m u₀ v₀ r₁ (Jacobi.positive j f₀) (Jacobi.positive j (Real.sqrt_pos.mpr w₂))
      l₀.ne' (fix _) (fix _) (fix _) q sq z₁
  have h : (1+j b)*j f-j b≤0 := by
    by_contra! x
    rcases (not_lt.mp w₂).eq_or_lt with y|y
    · rw [←p,y,map_zero] at x
      exact lt_irrefl _ x
    have v:=Jacobi.positive j (neg_pos.mpr y)
    rw [map_neg,p] at v
    exact x.not_ge (neg_pos.mp v).le
  obtain ⟨c₁,c₂⟩:=rigid m r₁ r₀ l₀ w₀ q h
  have a : D (1+j b)=0:=by rw [m.law.add,m.law.one,fix,zero_add]
  rw [c₁,c₂]
  exact ⟨Umbilic.killDiv m.law (fix _) a,Umbilic.killDiv m.law m.law.one a⟩

end
end Three.ShapeFlat
