import SliceRatesFinal

/-! A rotation modulo dilation transports the unit axis. -/
namespace Three.AxisChange
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma spin_commute (h o : V E) (Q : Idx → E) :
    rotor (h ×₃ o) Q+rotor o (rotor h Q)=rotor h (rotor o Q) := by
  have u (a : V E) : (h ×₃ o) ×₃ a+o ×₃ (h ×₃ a)=h ×₃ (o ×₃ a) := by
    rw [cross_double,double_cross,double_cross,dot_comm a h,dot_comm a o,dot_comm o h]
    abel
  funext i
  rcases i with i|i
  · exact congrFun (u (Ruler.x Q)) i
  exact congrFun (u (Ruler.y Q)) i

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma orth (d : Delta g D) (i : o ⋆₃ w=0)
    (y : D ∘ w=h ×₃ w-a • w) : w ⋆₃ (D ∘ o-h ×₃ o)=0 := by
  have z := congrArg D i
  rw [dif_dot d.law,dot_comm (D ∘ o),y,dot_sub,dot_mul,i,mul_zero,sub_zero,
    dot_cycle o h w,cross_flip o h,←neg_one_smul E (h ×₃ o),mul_dot,neg_one_mul,
    dot_comm (h ×₃ o),d.law.zero] at z
  rw [dot_sub,sub_eq_add_neg,z]

lemma rotate_axis (p : UnitAxis Q o) (d : Delta g D) (e : D ∘ Q=rotor h Q-a • Q) :
    D ∘ o=h ×₃ o := by
  apply sub_eq_zero.mp
  apply perp_zero p.det (orth d p.plane.1 (congrArg Ruler.x e))
    (orth d p.plane.2 (congrArg Ruler.y e))
  have z := congrArg D p.axis
  rw [dif_dot d.law,dot_comm (D ∘ o),d.law.one] at z
  rw [dot_sub,dot_comm o (h ×₃ o),cross_dot_r,sub_zero]
  apply mul_left_cancel₀ (show (2:E)≠0 by norm_num)
  linear_combination z

lemma rotate_t (p : UnitAxis Q o) (d : Delta g D) (e : D ∘ Q=rotor h Q-a • Q) :
    D ∘ rotor o Q=rotor h (rotor o Q)-a • rotor o Q := by
  rw [rotor_change d.law,rotate_axis p d e,e,AxesPlane.turn_sub,AxesPlane.turn_scale,
    ←add_sub_assoc,spin_commute]

end
end Three.AxisChange
