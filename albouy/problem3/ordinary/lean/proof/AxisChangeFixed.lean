import AxisChangeRotate

/-! A fixed nonzero vector can neither lie in the moving plane nor be its normal. -/
namespace Three.AxisChange
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E}

variable (p : UnitAxis Q o) (n₀ : FullNormal.Normal m g Q N)
include p n₀

lemma tilt (h : V E) : ∃ D, Delta g D ∧ D ∘ o=h ×₃ o := by
  obtain ⟨a,D,d,e⟩ := n₀.reduce (rotor h Q)
  exact ⟨D,d,rotate_axis p d e⟩

variable (y : ∀ D, Delta g D → D ∘ l=0) (l₀ : l≠0)
include y l₀

theorem transverse : o ⋆₃ l≠0 := by
  intro e
  obtain ⟨D,d,t⟩ := tilt p n₀ (o ×₃ l)
  have u := congrArg D e
  rw [dif_dot d.law,t,cross_double,p.axis,e,one_smul,zero_smul,sub_zero,
    y D d,dot_zero,add_zero,d.law.zero] at u
  exact (Umbilic.pos l₀).ne' u

theorem off_axis : o ×₃ l≠0 := by
  intro e
  have u := transverse p n₀ y l₀
  have z : Ruler.x Q≠0 := fun a => p.triangle (by rw [a,zero_cross])
  have i : l ⋆₃ Ruler.x Q=0 := by
    have b := congrArg (fun v => v ⋆₃ Ruler.x Q) (double_cross o o l)
    rw [e,cross_zero,zero_dot,sub_dot,mul_dot,mul_dot,p.axis,p.plane.1,mul_zero,
      one_mul,zero_sub,eq_comm,neg_eq_zero] at b
    exact b
  obtain ⟨D,d,t⟩ := tilt p n₀ (Ruler.x Q)
  have b := congrArg (fun v => D ∘ v) e
  rw [dif_cross d.law,t,cross_double,i,dot_comm l o,zero_smul,
    y D d,cross_zero,add_zero,dif_zero d.law,zero_sub,neg_eq_zero] at b
  exact (smul_ne_zero u z) b

end
end Three.AxisChange
