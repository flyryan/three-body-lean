import RigidityVieta

/-! Differentiating the sum forces a negative total transverse square if the three rates differ. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {a b c d p q t s x y z k l u v w r f g : E} {D : E → E}


lemma Parabola.spread (i : Parabola D a b c d x y) (j : Parabola D a b c d t s)
    (k : Parabola D a b c d u v) (l : Law D) (e : x≠t) (e' : x≠u) (e'' : t≠u) :
    (y-x^2)+(s-t^2)+(v-u^2) = -(5/3)*((x-t)^2+(x-u)^2+(t-u)^2) := by
  obtain ⟨z,r⟩ := i.vieta j k l e e' e''
  have dz := congrArg D z
  rw [l.add,prodD l,prodD l,num_three l,num_eight l,l.add,l.add,i.slope,
    j.slope,k.slope,l.zero] at dz
  unfold linear at r
  rw [i.value,j.value,k.value]
  linear_combination 3/4*r - dz/4 + (b/4-c/4+5/3*(x+t+u))*z

lemma Parabola.collision (i : Parabola D a b c d x y) (j : Parabola D a b c d t s)
    (k : Parabola D a b c d u v) (l : Law D) : x=t ∨ x=u ∨ t=u := by
  by_contra! h
  have z := i.spread j k l h.1 h.2.1 h.2.2
  linarith only [i.bound,j.bound,k.bound,z,sq_pos_of_ne_zero (sub_ne_zero.mpr h.1),
    _root_.sq_nonneg (x-u),_root_.sq_nonneg (t-u)]

end
end Three.Rigidity
