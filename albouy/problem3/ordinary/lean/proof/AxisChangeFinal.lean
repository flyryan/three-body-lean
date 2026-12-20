import AxisChangeNormal

/-! The projected moments and both nonzero angular components. -/
namespace Three.AxisChange
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma projected (m : Data) (g : ℝ →+* E) (u : Sphere.Flat o Q) (W : Idx → E) :
    Sphere.spin m g Q (AxesPlane.along o W)=Sphere.spin m g Q W-
      (o ⋆₃ Sphere.spin m g Q W) • o := by
  rw [AxesPlane.along,spinSum,spin_rotor m g u,Oval.sym m g Q _,rotation_work,
    spin_flip m g W Q,←neg_one_smul E (Sphere.spin m g Q W),
    dot_mul,neg_one_mul,neg_smul,sub_eq_add_neg]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma fixed_projection (d : Delta g D) (u : Sphere.Flat o Q) (a : D ∘ o=0)
    (b : D ∘ Sphere.spin m g Q W=0) : D ∘ Sphere.spin m g Q (AxesPlane.along o W)=0 := by
  rw [projected m g u,dif_sub d.law,dif_smul d.law,dif_dot d.law,a,b,
    zero_dot,dot_zero,zero_add,zero_smul,smul_zero,add_zero,sub_zero]

variable (p : UnitAxis Q o) (n₀ : FullNormal.Normal m g Q N)
include p n₀

theorem nonzero (v : Motion m g Q U A F Z) (l₀ : Sphere.spin m g Q U≠0) :
    Oval.weight m g (rotor o Q) U≠0 ∧ AxesPlane.along o U≠0 := by
  rw [rotation_work]
  refine ⟨transverse p n₀ v.angular l₀,?_⟩
  intro e
  have a := within_flat o U
  rw [AxesPlane.within,e,sub_zero] at a
  exact off_axis p n₀ v.angular l₀ (flatSpin m g p.plane a)

theorem fixed (v : Motion m g Q U A F Z) (d : Delta g T) (q : T ∘ Q=rotor o Q) :
    T ∘ Sphere.spin m g Q (AxesPlane.along o N)=0 ∧ T ∘ Sphere.spin m g Q (AxesPlane.along o U)=0 := by
  have a := p.stationary d (by rw [q];exact planar _ _)
  exact ⟨fixed_projection d p.plane a (normal_spin p n₀ d q),
    fixed_projection d p.plane a (v.angular T d)⟩

end
end Three.AxisChange
