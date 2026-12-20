import ReachFinal

/-! A simple root of the moving side is missed by the translated quadratic. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}


open Polynomial ZPlane

lemma translate (x y : V E) (t : E) :
    lengthAt (x+y) y t=lengthAt x y t+2*(x ⋆₃ y)+(1+2*t)*(y ⋆₃ y) := by
  rw [length_expand,length_expand,add_dot,add_dot,dot_add,dot_add,dot_comm y x]
  ring

lemma separate [CharZero E] [IsAlgClosed E] (g : Good x y) :
    ∃ t, lengthAt x y t=0 ∧ lengthAt (x+y) y t≠0 := by
  obtain ⟨t,s,_,_,w,a,b⟩ := qroots g
  by_cases u : lengthAt (x+y) y t=0
  · refine ⟨s,b,fun v => w ?_⟩
    rw [translate,a] at u
    rw [translate,b] at v
    apply mul_right_cancel₀ g.2.1
    apply mul_left_cancel₀ (two_ne_zero : (2:E)≠0)
    linear_combination u-v
  exact ⟨t,a,u⟩

lemma mark [CharZero E] [IsAlgClosed E] (d : Law D) (g : Good x y)
    (a : D ∘ x=y) (b : D ∘ y=0) :
    ∃ t, Simple d t (x ⋆₃ x) ∧ Away d t (y ⋆₃ y) ∧ Away d t ((x+y) ⋆₃ (x+y)) := by
  obtain ⟨t,i,j⟩ := separate g
  have p : (track d).vec x y := fun k => congrFun a k
  have q : (track d).vec y 0 := fun k => congrFun b k
  have z : (track d).vec (x+y) y := by
    intro k
    change D (x k+y k)=y k
    rw [d.add,show D (x k)=_ from congrFun a k,show D (y k)=0 from congrFun b k,add_zero]
  refine ⟨t,⟨_,qmem _ p q,qzero _ _,(qeval _ _ _).trans i,qsimple g i⟩,
    Away.fixed d t ?_ g.2.1,⟨_,qmem _ z q,qzero _ _,?_⟩⟩
  · rw [dif_dot d,b,zero_dot,dot_zero,add_zero]
  rwa [qeval]

end
end Three.Shear
