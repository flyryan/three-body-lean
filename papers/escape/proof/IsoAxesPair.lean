import IsoAxesFixed

/-! Two Newtonian axes give the two signed rate equations. -/
namespace Three.IsoAxes
noncomputable section
open ZPlane LogPole LinePole
variable {E : Type} [Field E] [CharZero E] {F W : E → E}
  {X U : V E} {a s x : E}
  {c : ℝ →+* E} {G m M : ℝ} {d b : E} {Y V₀ : V E}


structure Pair (c : ℝ →+* E) (G m M : ℝ) (F : E → E)
    (X Y U V₀ : V E) (x d a b : E) : Prop where
  base : Axis F X U a (IsoPair.along c G m M x d)
  altitude : Axis F Y V₀ b (IsoPair.across c G m M d)
  fix : ∀ t,F (c t)=0
  gravity : 0<G
  twin : 0<m
  apex : 0<M
  size : X ⋆₃ X=x^2
  span : Y ⋆₃ Y=IsoPair.width x d
  nx : x≠0
  nd : d≠0

variable (p : Pair c G m M F X Y U V₀ x d a b)
include p

theorem Pair.model : IsoPair.Model c G m M F x d a b := by
  refine ⟨p.base.law,p.fix,p.gravity,p.twin,p.apex,p.nx,p.nd,p.span.symm.trans_ne p.altitude.norm,
    p.base.base p.nx p.size,?_,p.base.rate,p.altitude.rate⟩
  rw [←p.span,p.altitude.length]

theorem Pair.fixed (l : Law W) (f : ∀ z,F z=0 → W z=0) (u : W x=0) (v : W d=0) :
    W ∘ X=0 ∧ W ∘ Y=0 := by
  refine ⟨p.base.fixed l f ?_,p.altitude.fixed l f ?_⟩
  · rw [p.size,powerD l,u,mul_zero]
  rw [p.span,IsoPair.width,l.sub,prodD l,LineWall.digit l,powerD l,powerD l,u,v]
  ring

end
end Three.IsoAxes
