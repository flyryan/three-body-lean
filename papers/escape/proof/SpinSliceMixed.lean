import SpinSliceDecompose

/-! The perpendicular component of the mixed curvature identity. -/
namespace Three.SpinSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {N₀ α u : Idx → E} {τ ρ : E → E → E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma project_right (i : o ⋆₃ o=1) (a : Moment.Vertical o W) (U : Idx → E) :
    Oval.weight m g W (AxesPlane.along o U)=Oval.weight m g W U := by
  have h := a.orth m g i (within_flat o U)
  rw [AxesPlane.within,right_sub,sub_eq_zero] at h
  exact h.symm

variable (r₀ : Rotation m g Q N o k T)
include r₀

omit r₀ [LinearOrder E] [IsStrictOrderedRing E] in
lemma full_rate (y : Mixed.Curvature m g Q U N k) (v : Horizontal m g Q D) :
    Oval.weight m g (residual Q N o k D) U+
    Oval.weight m g (D ∘ AxesPlane.along o N) U=0 := by
  rw [residual,AxesPlane.within,subV v.delta.law,minus,minus,Oval.coeff,
    y.mixed v.delta v.spin]
  ring

lemma Rotation.mixed (w : Motion m g Q U A F Z) (y : Mixed.Curvature m g Q U N k)
    (v : Horizontal m g Q D) :
    Oval.weight m g (D ∘ AxesPlane.along o N-
      component m g Q N o k D Q • AxesPlane.along o N) (AxesPlane.along o U)=
      -(component m g Q N o k D (rotor o Q))*Oval.weight m g (rotor o Q) U := by
  have a := full_rate (o:=o) y v
  rw [r₀.decompose y v,Oval.lin,Oval.coeff,Oval.coeff,AxesPlane.within,minus,
    r₀.n.orthogonal w.velocity] at a
  have b := Moment.vert r₀.p.axis N
  rw [project_right r₀.p.axis ((b.change v.delta (v.axis r₀.p)).sub (b.smul _)),minus,Oval.coeff]
  linear_combination a

lemma Rotation.axial (w : Motion m g Q U A F Z) : T (Oval.weight m g (rotor o Q) U)=0 := by
  rw [rotation_work,dif_dot r₀.dt.law,r₀.axis,w.angular T r₀.dt,zero_dot,dot_zero,zero_add]

end
end Three.SpinSlice
