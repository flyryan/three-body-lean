import OvalTogether

/-! A chord extends any real target velocity to the generic point. Only its squared difference from the current velocity occurs in the denominator. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {Z : E → E}
  {q u v w : Idx → E} {t : Edge}


def turn (m : Data) (g : ℝ →+* E) (u v : Idx → E) :=
  u+(-(2*weight m g u (v-u))/weight m g (v-u) (v-u)) • (v-u)

lemma expand (m : Data) (g : ℝ →+* E) (u w : Idx → E) (a : E) :
    weight m g (u+a • w) (u+a • w)=weight m g u u+a*(2*weight m g u w+a*weight m g w w) := by
  rw [lin,coeff,sym m g u (_+_),lin,coeff,sym m g w u,sym m g w (_+_),lin,coeff]
  ring

lemma onOval (n : weight m g (v-u) (v-u)≠0) :
    weight m g (turn m g u v) (turn m g u v)=weight m g u u := by
  rw [turn,expand,div_mul_cancel₀ _ n,add_neg_cancel,mul_zero,add_zero]

lemma reaches (n : weight m g (v-u) (v-u)≠0)
    (p : weight m g v v=weight m g u u) : turn m g u v=v := by
  have g' := expand m g u (v-u) 1
  rw [one_smul,add_sub_cancel,one_mul,one_mul,p] at g'
  have h := eq_neg_of_add_eq_zero_right (add_eq_left.mp g'.symm)
  rw [turn,←h,div_self n,one_smul,add_sub_cancel]

lemma onRails {p : Bool → V E} (i : Along t p u) (j : Along t p v) :
    Along t p (turn m g u v) := by
  have w : Along t p (v-u) := by
    simpa only [one_smul,neg_one_smul,sub_eq_add_neg] using combine (a:=(1:E)) (b:=-1) j i
  unfold turn
  simpa only [one_smul] using combine (a:=(1:E))
    (b:= -(2*weight m g u (v-u))/weight m g (v-u) (v-u)) i w

end
end Three.Oval
