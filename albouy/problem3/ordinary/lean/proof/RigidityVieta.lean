import RigidityRiccati

/-! A common cubic fixes two symmetric functions of the three rates. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {a b c d p q t s x y z k l u v w r f g : E} {D : E → E}


lemma Parabola.pair (i : Parabola D a b c d x y) (j : Parabola D a b c d t s)
    (l : Law D) (e : x≠t) :
    40*(x^2+x*t+t^2)+15*c*(x+t)+linear D a b c d=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr e)
  rw [mul_zero]
  linear_combination i.cubic l - j.cubic l

lemma Parabola.vieta (i : Parabola D a b c d x y) (j : Parabola D a b c d t s)
    (k : Parabola D a b c d u v) (l : Law D) (e : x≠t) (e' : x≠u) (e'' : t≠u) :
    3*c+8*(x+t+u)=0 ∧ linear D a b c d=40*(x*t+x*u+t*u) := by
  have z : 3*c+8*(x+t+u)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr e'')
    rw [mul_zero]
    linear_combination (i.pair j l e - i.pair k l e')/5
  exact ⟨z, by linear_combination i.pair j l e - 5*(x+t)*z⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma num_eight (l : Law D) : D 8=0 := by
  have o : D (3+5)=0 := by rw [l.add,num_three l,num_five l,zero_add]
  norm_num at o
  exact o

end
end Three.Rigidity
