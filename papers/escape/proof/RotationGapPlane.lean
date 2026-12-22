import RotationGapForce

/-! Once the perpendicular component vanishes, the full normal must be radial. -/
namespace Three.RotationGap
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {β α u u₁ : Idx → E} {f g₁ : E}

variable (r₀ : SpinSlice.Rotation m g Q N o k T) (w₀ : Motion m g Q U A F Z)
include r₀ w₀

variable (y₀ : Mixed.Curvature m g Q U N k) (l₀ : Sphere.spin m g Q U≠0)
include y₀ l₀

lemma no_turn (v : SpinSlice.Horizontal m g Q D) :
    Oval.weight m g (D ∘ N) (rotor o Q)=0 := by
  have z := normal r₀ w₀ y₀ l₀
  have a := r₀.mixed w₀ y₀ v
  rw [z,zeroV v.delta.law,smul_zero,sub_zero,Oval.sym m g 0 _,right_zero,eq_comm] at a
  have j := neg_eq_zero.mp ((mul_eq_zero.mp a).resolve_right
    (AxisChange.nonzero r₀.p r₀.n w₀ l₀).1)
  rw [SpinSlice.component,div_eq_zero_iff] at j
  have b := j.resolve_right r₀.n.size.ne'
  rw [SpinSlice.residual,AxesPlane.within,z,sub_zero,minus,Oval.coeff,
    Oval.sym m g (D ∘ Q) (rotor o Q),rotation_work,v.spin,dot_zero,mul_zero,sub_zero] at b
  exact b

theorem radial : N=Q := by
  have a := within_flat o N
  rw [AxesPlane.within,normal r₀ w₀ y₀ l₀,sub_zero] at a
  have h : Moves g Q (rotor o (N-Q)) := by
    apply (r₀.n.tangent _).mpr
    rw [AxesPlane.turn_sub,right_sub,Torque.perpendicular,r₀.qt,sub_zero]
  obtain ⟨D,d,e⟩ := h
  have v : SpinSlice.Horizontal m g Q D := by
    refine ⟨d,?_⟩
    rw [e,spin_rotor m g r₀.p.plane,right_sub,Oval.sym m g Q N,r₀.n.norm,sub_self,zero_smul]
  have j := congrArg D r₀.qt
  rw [metric_rate m d,no_turn r₀ w₀ y₀ l₀ v,zero_add,turn_rate d (v.axis r₀.p),e,
    turn_turn r₀.p.axis (a.diff r₀.p.plane),neg_right,d.law.zero,neg_eq_zero] at j
  by_contra p
  have b := (Oval.positive m g (sub_ne_zero.mpr p)).ne'
  apply b
  rw [minus,j,right_sub,Oval.sym m g Q N,r₀.n.norm,sub_self,sub_zero]

end
end Three.RotationGap
