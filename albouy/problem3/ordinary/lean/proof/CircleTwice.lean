import CircleComplex

/-! Two projected quarter-turns recover the horizontal projection off the position radius. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable (v : Motion m g Q U A F Z)
include v


lemma twice (q : narrow m g Q) (c : constrained g Q) (l : across m g Q U)
    (y : allowed m g Q Y) (d : Oval.weight m g (Y-t • Q) Q=0) : Moves g Q (Y-t • Q) := by
  have u := quarter v q c l y ((Oval.sym m g _ _).trans d)
  have h : Sphere.spin m g Q (Y-t • Q)=0 := by
    rw [spinSub,spinScale,radial_spin,smul_zero,y.2,sub_zero]
  have z : Oval.weight m g Q (rotor (pole Q) (Y-t • Q)-(0:E) • Q)=0 := by
    rw [zero_smul,sub_zero,Oval.sym,rotation_work,spin_flip,h,neg_zero,dot_zero]
  have j := (quarter v q c l u z).1
  rw [zero_smul,sub_zero,pole,double_rotor (plane_of_spin v.triangle h)] at j
  exact j.cancel (neg_ne_zero.mpr (Umbilic.pos v.triangle).ne')

lemma normal_position (q : narrow m g Q) (c : constrained g Q) (l : across m g Q U)
    (z : ¬Moves g Q Q) : normal m g Q Q := by
  intro X t
  obtain ⟨a,i⟩ := reject m g (live v.triangle) X
  have b := t.1.sub (twice v q c l t i)
  rw [sub_sub_cancel] at b
  have j : a=0 := by
    by_contra n
    exact z (b.cancel n)
  rw [j,zero_smul,sub_zero] at i
  exact (Oval.sym m g Q X).trans i

lemma paused (q : narrow m g Q) (c : constrained g Q) (l : across m g Q U)
    (z : ¬Moves g Q Q) : Oval.weight m g Q U=0 := by
  obtain ⟨R,H,e⟩ := split v q
  have f := rate_pairing v.triangle (radial_spin m g Q) (no_work v c e)
  rw [e.sum,Oval.sym,Oval.lin,Oval.sym m g R,Oval.sym m g H,
    f,normal_position v q c l z H e.tangent,add_zero]

end
end Three.Circle
