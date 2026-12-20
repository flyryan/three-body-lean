import AspectRatio

/-! How the projected force equations transform under a common change of length and force units. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}


lemma scale_pull (m : Data) (g : ℝ →+* E) (f : Edge → E) (Q : Idx → E)
    (b c : E) : Rigidity.pull m g (b • f) (c • Q)=(b*c) • Rigidity.pull m g f Q := by
  have j := Rigidity.pull_pair m g f b 0 f (c • Q)
  rw [zero_smul,zero_smul,add_zero,add_zero] at j
  rw [j,mul_smul]
  congr 1
  funext k
  rcases k with i|i <;>
    simp only [Rigidity.pull,mix,pack,Ruler.x,Ruler.y,Sum.elim_inl,Sum.elim_inr,
      Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def projection (m : Data) (g : ℝ →+* E) (Q : Idx → E) (f : Edge → E) (a : E) :=
  Torque.amended m g Q (Rigidity.pull m g f Q) a

lemma scale_projection (m : Data) (g : ℝ →+* E) (f : Edge → E) (Q : Idx → E)
    (a b c : E) : projection m g (c • Q) (b • f) a=(b*c^3) • projection m g Q f a := by
  rw [projection,projection,scale_pull,Torque.amended,Torque.amended,Oval.coeff,Oval.coeff,
    right_coeff,right_coeff,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  congr 2 <;> ring

lemma proportional_scale (i : s*Rigidity.square P .x=t*Rigidity.square P .y) (b : E) :
    s*Rigidity.square (b • P) .x=t*Rigidity.square (b • P) .y := by
  have j (u : Edge) : B u (b • P)=b • B u P := Axial.scale b u false _
  unfold Rigidity.square at *
  rw [j,j,mul_dot,mul_dot,dot_mul,dot_mul]
  linear_combination b^2*i

end
end Three.Aspect
