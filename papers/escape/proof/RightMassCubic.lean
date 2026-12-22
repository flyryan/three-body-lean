import RightMassData

/-! A strict sign without expanding the full expression in the mass ratios. -/
namespace Three.RightMass
noncomputable section
open Three RatioLocal 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}


variable [LinearOrder E] [IsStrictOrderedRing E]

lemma low (h₀ : 0<h) : check (3/4:E) h<0 := by
  rw [show check (3/4:E) h= -9*(688*h^2+776*h+22291)/32 by unfold check;ring]
  have : 0<9*(688*h^2+776*h+22291)/32:=by positivity
  linarith

lemma high (h₀ : 0<h) (v : 3≤2*a) (n : 3*h<2*a) : 0<check a h := by
  let m:=2*a-3
  have l:0≤m:=sub_nonneg.mpr v
  have p:0<a:=by linarith
  have i:0<188*a^2+66*a*h+2007*a+531*h-666:=by
    have : 0<188*a^2+66*a*h+531*h:=by positivity
    linarith
  rw [show check a h=55*m^3/36+911*m^2/4+19281*m/4+1185/4+
    (2*a-3*h)*(188*a^2+66*a*h+2007*a+531*h-666)/9 by unfold check m;ring]
  have k:0<2*a-3*h:=sub_pos.mpr n
  positivity

end
end Three.RightMass
