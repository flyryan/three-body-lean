import AxisChangeFixed

/-! When the in-plane rotation is tangent, it fixes the angular moment of the normal. -/
namespace Three.AxisChange
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E}

variable (p : UnitAxis Q o) (n₀ : FullNormal.Normal m g Q N)
include p n₀

variable (v : Delta g T) (q : T ∘ Q=rotor o Q)
include v q

omit p [LinearOrder E] [IsStrictOrderedRing E] in
lemma n_orth : Oval.weight m g N (rotor o Q)=0 := n₀.orthogonal ⟨T,v,q⟩

omit p [LinearOrder E] [IsStrictOrderedRing E] in
lemma n_rate : Oval.weight m g (T ∘ N) Q=0 := by
  have z := congrArg T n₀.norm
  rw [metric_rate m v,metric_rate m v,q,n_orth n₀ v q,Oval.sym m g (rotor o Q) Q,
    Torque.perpendicular,add_zero,add_zero] at z
  exact z

lemma transport (h : V E) : h ⋆₃ (T ∘ Sphere.spin m g Q N)=0 := by
  obtain ⟨a,D,d,e⟩ := n₀.reduce (rotor h Q)
  have y := congrArg D (n_orth n₀ v q)
  rw [metric_rate m d,rotate_t p d e,right_sub,right_coeff,n_orth n₀ v q,mul_zero,
    sub_zero,d.law.zero] at y
  have z := n₀.exchange v d
  rw [e,right_sub,right_coeff,n_rate n₀ v q,mul_zero,sub_zero,q] at z
  rw [spin_rate m v,q,dot_add,←rotation_work,←rotation_work,
    Oval.sym m g (rotor h Q) _,z,Oval.sym m g (rotor h (rotor o Q)) _,add_comm,y]

theorem normal_spin : T ∘ Sphere.spin m g Q N=0 := by
  funext i
  simpa only [dot_comm (unit i),dot_unit,Pi.zero_apply] using transport p n₀ v q (unit i)

end
end Three.AxisChange
