import IsotropyStretch

/-! Rates of squared moments and of mass norms. -/
namespace Three.Isotropy
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.Moment
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma moment_size (m : Data) (d : Delta g D) (u : o ⋆₃ o=1)
    (z : Vertical o X) (i : o ⋆₃ h=0) (e : D ∘ Q=rotor h W-a • Q) :
    D (Sphere.spin m g Q X ⋆₃ Sphere.spin m g Q X)=
      2*(-Oval.weight m g W X*(Sphere.spin m g Q X ⋆₃ h)-
      a*(Sphere.spin m g Q X ⋆₃ Sphere.spin m g Q X)+
      Sphere.spin m g Q X ⋆₃ Sphere.spin m g Q (D ∘ X)) := by
  rw [dif_dot d.law,dot_comm (D ∘ _),spin_rate m d,e,effect m g u z i,
    dot_add,dot_sub,←neg_one_smul E (Oval.weight m g W X • h),dot_mul,dot_mul,dot_mul]
  ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma mass_size (m : Data) (d : Delta g D) (X : Idx → E) :
    D (Oval.weight m g X X)=2*Oval.weight m g X (D ∘ X) := by
  rw [metric_rate m d,Oval.sym m g (D ∘ X),two_mul]

variable (y : Moment.Pair m g Q o W R) (p : UnitAxis Q o) (w₀ : W≠0)
include y p w₀

lemma cancel (e : Oval.weight m g W W=Oval.weight m g R R)
    (z : Oval.weight m g W R=0) (d : Delta g D) (b : D ∘ o=0) :
    Sphere.spin m g Q W ⋆₃ Sphere.spin m g Q (D ∘ W)=
    Sphere.spin m g Q R ⋆₃ Sphere.spin m g Q (D ∘ R) := by
  have a := congrArg D e
  rw [mass_size m d,mass_size m d] at a
  have j := (dual y p w₀ e z (y.first.change d b)).1
  have v := (dual y p w₀ e z (y.second.change d b)).2
  rw [mul_left_cancel₀ two_ne_zero a,←v] at j
  exact mul_right_cancel₀ (Oval.positive m g w₀).ne' j

end
end Three.Isotropy
