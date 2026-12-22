import TorqueSphere

/-! Planar rotation and a constant external vector in the mass pairing. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E}


lemma right_add (m : Data) (g : ℝ →+* E) (X Y W : Idx → E) :
    Oval.weight m g X (Y+W)=Oval.weight m g X Y+Oval.weight m g X W := by
  rw [Oval.sym,Oval.lin,Oval.sym m g Y,Oval.sym m g W]

lemma flat_add (i : Sphere.Flat o X) (j : Sphere.Flat o Y) : Sphere.Flat o (X+Y) := by
  have a (x y : V E) (p : o ⋆₃ x=0) (q : o ⋆₃ y=0) : o ⋆₃ (x+y)=0 := by
    rw [dot_add,p,q,zero_add]
  exact ⟨a _ _ i.1 j.1,a _ _ i.2 j.2⟩

lemma turns (o : V E) (X Y : Idx → E) (a b : E) :
    rotor o (a • X+b • Y)=a • rotor o X+b • rotor o Y := by
  have p (x y : V E) : o ×₃ (a • x+b • y)=a • (o ×₃ x)+b • (o ×₃ y) := by
    rw [cross_sum,cross_scaled,cross_scaled]
  funext i
  rcases i with i|i
  · exact congrFun (p (Ruler.x X) (Ruler.x Y)) i
  exact congrFun (p (Ruler.y X) (Ruler.y Y)) i

lemma turn_zero (X : Idx → E) : rotor 0 X=0 := by
  funext i
  rcases i with i|i
  · exact congrFun (zero_cross (Ruler.x X)) i
  exact congrFun (zero_cross (Ruler.y X)) i

lemma perpendicular (m : Data) (g : ℝ →+* E) (X : Idx → E) (o : V E) :
    Oval.weight m g X (rotor o X)=0 := by
  rw [Oval.sym,rotation_work,radial_spin,dot_zero]

lemma component (d : Delta g D) (p : D ∘ C=0) (m : Data) (X : Idx → E) :
    D (Oval.weight m g C X)=Oval.weight m g C (D ∘ X) := by
  rw [metric_rate m d,p,Oval.sym m _ 0,right_zero,zero_add]

end
end Three.Torque
