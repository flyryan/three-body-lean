import AxesPlaneUnit

/-! Mass pairing, quarter-turns, and the normal projection. -/
namespace Three.AxesPlane
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw
variable {E : Type} [Field E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E}


lemma turn_add (o : V E) (X Y : Idx → E) :
    rotor o (X+Y)=rotor o X+rotor o Y := by
  simpa only [one_smul] using turns o X Y 1 1

lemma turn_scale (o : V E) (X : Idx → E) (a : E) :
    rotor o (a • X)=a • rotor o X := by
  simpa only [zero_smul,add_zero] using turns o X X a 0

lemma turn_neg (o : V E) (X : Idx → E) : rotor o (-X)= -rotor o X := by
  simpa only [neg_one_smul] using turn_scale o X (-1)

lemma turn_sub (o : V E) (X Y : Idx → E) :
    rotor o (X-Y)=rotor o X-rotor o Y := by
  rw [sub_eq_add_neg,turn_add,turn_neg,sub_eq_add_neg]

lemma turn_turn (i : o ⋆₃ o=1) (p : Sphere.Flat o X) : rotor o (rotor o X)= -X := by
  rw [double_rotor p,i,neg_one_smul]

lemma turn_rate (d : Delta g D) (i : D ∘ o=0) (Q : Idx → E) :
    D ∘ rotor o Q=rotor o (D ∘ Q) := by
  rw [rotor_change d.law,i,turn_zero,zero_add]

lemma turn_skew (m : Data) (g : ℝ →+* E) (o : V E) (Q U : Idx → E) :
    Oval.weight m g (rotor o Q) U= -Oval.weight m g Q (rotor o U) := by
  rw [Oval.sym m g Q,rotation_work,rotation_work,spin_flip m g Q U]
  rw [←neg_one_smul E (Sphere.spin m g U Q),dot_mul,neg_one_mul]

lemma neg_left (m : Data) (g : ℝ →+* E) (Q U : Idx → E) :
    Oval.weight m g (-Q) U= -Oval.weight m g Q U := by
  rw [←neg_one_smul E Q,Oval.coeff,neg_one_mul]

lemma neg_right (m : Data) (g : ℝ →+* E) (Q U : Idx → E) :
    Oval.weight m g Q (-U)= -Oval.weight m g Q U := by
  rw [←neg_one_smul E U,right_coeff,neg_one_mul]

lemma isometry (m : Data) (g : ℝ →+* E) (i : o ⋆₃ o=1)
    (p : Sphere.Flat o X) (Y : Idx → E) :
    Oval.weight m g (rotor o X) (rotor o Y)=Oval.weight m g X Y := by
  rw [rotation_work,spin_rotor m g p,dot_mul,i,mul_one]

lemma spin_planar (m : Data) (g : ℝ →+* E) (i : o ⋆₃ o=1)
    (p : Sphere.Flat o X) (q : Sphere.Flat o Y) :
    Sphere.spin m g X Y=Oval.weight m g (rotor o X) Y • o := by
  have k := double_cross o o (Sphere.spin m g X Y)
  rw [flatSpin m g p q,cross_zero,i,one_smul,eq_comm,sub_eq_zero] at k
  rw [rotation_work]
  exact k.symm

def along (o : V E) (X : Idx → E) := X+rotor o (rotor o X)

lemma along_perp (m : Data) (g : ℝ →+* E) (i : o ⋆₃ o=1)
    (p : Sphere.Flat o Y) (X : Idx → E) : Oval.weight m g (along o X) Y=0 := by
  rw [along,Oval.lin,turn_skew,Oval.sym m g (rotor o X),isometry m g i p,
    Oval.sym m g Y,add_neg_cancel]

lemma along_rate (d : Delta g D) (i : D ∘ o=0) (Q : Idx → E) :
    D ∘ along o Q=along o (D ∘ Q) := by
  unfold along
  funext j
  change D (Q j+rotor o (rotor o Q) j)=D (Q j)+rotor o (rotor o (D ∘ Q)) j
  rw [d.law.add]
  exact congrArg (fun a => D (Q j)+a) (congrFun ((turn_rate d i _).trans
    (congrArg (rotor o) (turn_rate d i Q))) j)

end
end Three.AxesPlane
