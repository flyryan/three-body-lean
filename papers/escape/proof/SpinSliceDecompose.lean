import SpinSliceResidual

/-! The normal and the tangent rotation account for every remaining planar term. -/
namespace Three.SpinSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {N₀ α u : Idx → E} {τ ρ : E → E → E}

variable (r₀ : Rotation m g Q N o k T)
include r₀

lemma Rotation.vanish (p : Sphere.Flat o X)
    (b : Oval.weight m g X Q=0) (e : Oval.weight m g X (rotor o Q)=0)
    (a : ∀ W, allowed m g Q W → Oval.weight m g X W=0) : X=0 := by
  obtain ⟨c,k⟩ := r₀.n.reduce X
  have h : Sphere.spin m g Q (X-c • Q)=0 := by
    rw [spinSub,spinScale,radial_spin,smul_zero,sub_zero,spin_planar m g r₀.p.axis r₀.p.plane p,
      Oval.sym,e,zero_smul]
  have u := a _ ⟨k,h⟩
  rw [right_sub,right_coeff,b,mul_zero,sub_zero] at u
  by_contra v
  exact (Oval.positive m g v).ne' u

lemma Rotation.decompose (y : Mixed.Curvature m g Q U N k)
    (v : Horizontal m g Q D) :
    residual Q N o k D=
      component m g Q N o k D Q • AxesPlane.within o N+
      component m g Q N o k D (rotor o Q) • rotor o Q := by
  apply sub_eq_zero.mp
  apply r₀.vanish
  · exact (r₀.residual_flat v).diff
      (flat_add (flat_scale (within_flat o N) _) (flat_scale (planar _ _) _))
  · rw [minus,Oval.lin,Oval.coeff,Oval.coeff,within_pair m g r₀.p.axis r₀.p.plane,
      r₀.n.norm,Oval.sym m g (rotor o Q) Q,Torque.perpendicular,mul_zero,add_zero,
      component,div_mul_cancel₀ _ r₀.n.size.ne',sub_self]
  · rw [minus,Oval.lin,Oval.coeff,Oval.coeff,within_pair m g r₀.p.axis (planar _ _),
      r₀.qt,mul_zero,zero_add,isometry m g r₀.p.axis r₀.p.plane,
      component,div_mul_cancel₀ _ r₀.n.size.ne',sub_self]
  intro W w
  rw [minus,r₀.residual_orth y v w,Oval.lin,Oval.coeff,Oval.coeff,
    within_pair m g r₀.p.axis (r₀.p.horizontal w.2),r₀.n.orthogonal w.1,
    rotation_work,w.2,dot_zero,mul_zero,mul_zero,add_zero,sub_zero]

end
end Three.SpinSlice
