import SpaceFixedFinal

/-! The four scalar equations expected of a moving shape. -/
namespace Three.SpaceRows
noncomputable section
open Three RatioLocal 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}


structure Row (E : Type) where
  α : E
  β : E
  γ : E
  θ : E
  K : E
  L : E
  p₂ : E
  p₁ : E
  p₀ : E
  q₁ : E
  q₀ : E
  t₁ : E
  t₀ : E

def radial (C : Row E) (r w x : E) := C.α*r+C.β*w+C.γ*x+C.θ

def condition (C : Row E) (r w x : E) :=
  C.p₂*r^2+C.p₁*r+C.p₀+(C.q₁*r+C.q₀)*w+(C.t₁*r+C.t₀)*x

structure System (C : Row E) (D : E → E) (r w x : E) : Prop where
  first : D r= -r*w+radial C r w x
  second : D w=4*r^2-2*w^2-6*w-4-4*radial C r w x+(C.K*r+C.L)*x
  third : D x=(r-2*w-3)*x
  test : condition C r w x=0
  active : x≠0

structure Chart (G : Clock D s) (C : Row E) : Prop where
  α : at0 G C.α 0
  β : at0 G C.β 3
  γ : at0 G C.γ (-1)
  θ : at0 G C.θ 0
  K : at0 G C.K (-1)
  L : at0 G C.L (-1)
  p₂ : at0 G C.p₂ 12
  p₁ : at0 G C.p₁ 0
  p₀ : at0 G C.p₀ (-12)
  q₁ : at0 G C.q₁ (-6)
  q₀ : at0 G C.q₀ (-54)
  t₁ : at0 G C.t₁ (-2)
  t₀ : at0 G C.t₀ 12

def limit (E : Type) [Field E] : Row E :=
  ⟨0,3,-1,0,-1,-1,12,0,-12,-6,-54,-2,12⟩

end
end Three.SpaceRows
