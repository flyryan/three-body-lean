import MomentFinal

/-! An in-plane stretch that separates the two orthogonal moment directions. -/
namespace Three.Isotropy
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.Moment
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma parallel (u : o ⋆₃ o=1) (z : o ×₃ w=0) : (o ⋆₃ w) • o=w := by
  apply sub_eq_zero.mp
  simpa only [double_cross,u,one_smul] using (congrArg (fun x => o ×₃ x) z).trans (cross_zero o)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma side (u : o ⋆₃ o=1) (z : Vertical o W) (i : o ⋆₃ h=0) : Sphere.Flat h W := by
  have b (w : V E) (v : o ×₃ w=0) : h ⋆₃ w=0 := by
    calc
      _ = h ⋆₃ ((o ⋆₃ w) • o) := by rw [parallel u v]
      _ = 0 := by rw [dot_mul,dot_comm h o,i,mul_zero]
  exact ⟨b _ (congrArg Ruler.x z),b _ (congrArg Ruler.y z)⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma planar_stretch (z : Vertical o W) (h : V E) : Sphere.Flat o (rotor h W) := by
  have b (w : V E) (v : o ×₃ w=0) : o ⋆₃ (h ×₃ w)=0 := by
    rw [dot_cycle,cycle_dot,cycle_dot,cross_flip w o,v,neg_zero,zero_dot]
  exact ⟨b _ (congrArg Ruler.x z),b _ (congrArg Ruler.y z)⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma direct (m : Data) (g : ℝ →+* E) (u : o ⋆₃ o=1)
    (z : Vertical o X) (i : o ⋆₃ h=0) (W : Idx → E) :
    Sphere.spin m g (rotor h W) X= -(Oval.weight m g W X • h) := by
  rw [spin_flip,spin_rotor m g (side u z i),Oval.sym]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma effect (m : Data) (g : ℝ →+* E) (u : o ⋆₃ o=1)
    (z : Vertical o X) (i : o ⋆₃ h=0) (Q W : Idx → E) (a : E) :
    Sphere.spin m g (rotor h W-a • Q) X=
      -(Oval.weight m g W X • h)-a • Sphere.spin m g Q X := by
  rw [spin_flip,spinSub,spinScale,spin_rotor m g (side u z i),Oval.sym m g X W,
    spin_flip m g X Q,smul_neg]
  abel

end
end Three.Isotropy
