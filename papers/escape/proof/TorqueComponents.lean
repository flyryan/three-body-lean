import TorqueCovariance

/-! Two scalar projections of a planar vector undergoing rotation and scaling. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E}


lemma components (d : Delta g D) (s : D ∘ o=0) (b : D ∘ C=0)
    (p : Sphere.Flat o X) (e : D ∘ X=k • X+z • rotor o X) :
    D (Oval.weight m g C X)=k*Oval.weight m g C X+z*Oval.weight m g C (rotor o X) ∧
    D (Oval.weight m g C (rotor o X))=k*Oval.weight m g C (rotor o X)-
      z*(o ⋆₃ o)*Oval.weight m g C X := by
  rw [component d b,component d b,rotor_change d.law,s,turn_zero,zero_add,e,turns,
    double_rotor p,right_add,right_coeff,right_coeff,right_add,right_coeff,right_coeff,right_coeff]
  constructor
  · rfl
  ring

lemma size (d : Delta g D) (e : D ∘ Q=Q+z • rotor o Q) :
    D (Oval.weight m g Q Q)=2*Oval.weight m g Q Q := by
  rw [metric_rate m d,Oval.sym m g (D ∘ Q),e,right_add,right_coeff,perpendicular]
  ring

lemma work (d : Delta g D) (e : D ∘ Q=Q+z • rotor o Q)
    (w : D ∘ A=(-(2:E)) • A+z • rotor o A) :
    D (Oval.weight m g A Q)= -Oval.weight m g A Q := by
  rw [metric_rate m d,e,w,Oval.lin,Oval.coeff,Oval.coeff,right_add,right_coeff,
    Oval.sym m g A (rotor o Q),rotation_work,rotation_work,spin_flip m g A Q]
  have p (x y : V E) : x ⋆₃ (-y)= -(x ⋆₃ y) := by
    rw [←neg_one_smul E y,dot_mul,neg_one_mul]
  rw [p]
  ring

end
end Three.Torque
