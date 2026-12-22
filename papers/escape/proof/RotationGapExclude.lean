import RotationGapPlane

/-! A tangent in-plane rotation is incompatible with nonzero total angular momentum. -/
namespace Three.RotationGap
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {β α u u₁ : Idx → E} {f g₁ : E}


lemma no_radius (w : Motion m g Q U A F Z) (n₀ : FullNormal.Normal m g Q Q) : False := by
  obtain ⟨a,b⟩ := n₀.reduce A
  have y := Circle.normal_force w n₀.narrow (n₀.orthogonal w.velocity)
  apply w.not_central a
  apply sub_eq_zero.mp
  refine Circle.vanish (m:=m) ?_ ⟨b,?_⟩
  · intro X c
    rw [minus,Oval.coeff,y X c,n₀.orthogonal c.1,mul_zero,sub_zero]
  rw [spinSub,w.force_spin,spinScale,radial_spin,smul_zero,sub_zero]

theorem exclude (w : Motion m g Q U A F Z) (n₀ : FullNormal.Normal m g Q N)
    (l₀ : Sphere.spin m g Q U≠0) (p : UnitAxis Q o) :
    ¬Moves g Q (rotor o Q) := by
  intro h
  obtain ⟨k,y⟩ := Mixed.curvature w n₀
  obtain ⟨t,P,B,I,x,s,j⟩ := Slice.choice n₀ p
  have i : s=0 := by
    have b := j.n.orthogonal (show Moves g Q t from j.tq.symm ▸ h)
    rw [nt j,neg_mul,neg_eq_zero] at b
    exact (mul_eq_zero.mp b).resolve_right (Slice.pos j).ne'
  subst s
  obtain ⟨T,r⟩ := SpinSlice.select j w y
  have e := radial r w y l₀
  exact no_radius w (e ▸ n₀)

theorem transverse (w : Motion m g Q U A F Z)
    (l₀ : Sphere.spin m g Q U≠0) (j : Slice.Shape m g Q N o t P B I x s) :
    s≠0 := by
  intro z
  apply exclude w j.n l₀ j.p
  have a := Slice.third j
  rwa [z,zero_smul,add_zero,j.tq] at a

end
end Three.RotationGap
