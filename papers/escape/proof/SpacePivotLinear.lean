import SpaceLiftFinal

/-! Separate the two linear equations for the unknown rates. -/
namespace Three.SpacePivot
noncomputable section
open Three RatioLocal SpaceRows SpaceMap SpaceLift LineValue LineTame 
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {α β γ δ χ ρ φ ω : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


def det (C : SpaceRows.Row F) (r : F) :=
  (C.β-r)*(C.t₁*r+C.t₀)-C.γ*(C.q₁*r+C.q₀)

def right (C : SpaceRows.Row F) (H : F → F) (r : F) :=
  H r-C.α*r-C.θ

def base (C : SpaceRows.Row F) (r : F) :=
  C.p₂*r^2+C.p₁*r+C.p₀

def first (C : SpaceRows.Row F) (H : F → F) (r : F) :=
  right C H r*(C.t₁*r+C.t₀)+C.γ*base C r

def second (C : SpaceRows.Row F) (H : F → F) (r : F) :=
  -(C.β-r)*base C r-(C.q₁*r+C.q₀)*right C H r

lemma solve (l : ∀ t,ι (H t)=D (ι t))
    (m : SpaceRows.System (transport ι C) D (ι r) W X) :
    ι (det C r)*W=ι (first C H r) ∧ ι (det C r)*X=ι (second C H r) := by
  have f:=m.first
  have g:=m.test
  simp only [condition,radial,transport] at f g
  simp only [first,second,right,base,det,map_add,map_sub,map_mul,map_pow,map_neg,l]
  constructor
  · linear_combination -(ι C.t₁*ι r+ι C.t₀)*f - ι C.γ*g
  · linear_combination (ι C.q₁*ι r+ι C.q₀)*f + (ι C.β-ι r)*g

lemma recover (l : ∀ t,ι (H t)=D (ι t))
    (m : SpaceRows.System (transport ι C) D (ι r) W X) (h : det C r≠0) :
    SpaceRows.System C H r (first C H r/det C r) (second C H r/det C r) := by
  obtain ⟨u,v⟩:=solve l m
  have n:ι (det C r)≠0:=(map_ne_zero _).mpr h
  apply (SpaceMap.system l).mp
  rw [map_div₀,map_div₀,←u,←v,mul_div_cancel_left₀ _ n,mul_div_cancel_left₀ _ n]
  exact m

end
end Three.SpacePivot
