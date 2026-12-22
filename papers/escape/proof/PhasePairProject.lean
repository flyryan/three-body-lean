import PhasePairClosed

/-! Transfer a variation through a field embedding without losing specified values. -/
namespace Three.PhasePair
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase IsoConic
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z ω a b : E}
  {L : Type*} [Field L] {g : E →+* L} {Y Z : L → L}


omit [CharZero E] in
theorem project (g : E →+* L) (d : Law Y) :
    ∃ D, Law D ∧ ∀ a b,Y (g a)=g b → D a=b := by
  let : Algebra E L:=g.toAlgebra
  obtain ⟨f,h⟩:=Module.Projective.exists_dual_eq_one E (one_ne_zero (α:=L))
  have q (a : E) (z : L) : f (g a*z)=a*f z:=by
    change f (a • z)=_
    rw [map_smul,smul_eq_mul]
  refine ⟨fun a=>f (Y (g a)),?_,?_⟩
  · constructor
    · intro a b
      rw [map_add,d.add,map_add]
    intro a b
    rw [map_mul,prodD d,map_add,mul_comm (Y (g a)),q,q]
    simp only [RingHom.id_apply]
    ring
  intro a b e
  change f (Y (g a))=b
  rw [e,←mul_one (g b),q,h,mul_one]

omit [CharZero E] in
theorem extend (g : E →+* L) (j : ∀ a,Y (g a)=g (F a))
    (h : ω∈base F x y) : g ω∈base Y (g x) (g y) := by
  intro Z l
  by_contra z
  obtain ⟨U,d,k,n⟩:=LineZero.restrict g l.1 z
  have w : Vertical F x y U:=by
    refine ⟨d,?_,k x l.2.2.1,k y l.2.2.2⟩
    intro a b
    exact k a (l.2.1 _ (by rw [j,b,map_zero]))
  exact one_ne_zero (n.symm.trans (h U w))

omit [CharZero E] in
theorem descend (g : E →+* L) (j : ∀ a,Y (g a)=g (F a))
    (h : Rotates Y (g x) (g y) (g u) (g v) (g a) (g b)) :
    Rotates F x y u v a b := by
  obtain ⟨Z,l,k,g₁,g₂,g₃,g₄,g₅,g₆⟩:=h
  obtain ⟨D,d,p⟩:=project g l
  refine ⟨D,d,fun r e=>p r 0 ?_,p x 0 ?_,p y 0 ?_,p u 0 ?_,p v 0 ?_,p a _ ?_,p b _ g₆⟩
  · rw [k _ (by rw [j,e,map_zero]),map_zero]
  · rw [g₁,map_zero]
  · rw [g₂,map_zero]
  · rw [g₃,map_zero]
  · rw [g₄,map_zero]
  rw [g₅,map_neg]

end
end Three.PhasePair
