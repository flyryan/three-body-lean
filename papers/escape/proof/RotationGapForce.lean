import RotationGapBracket

/-! The two required horizontal directions always exist. -/
namespace Three.RotationGap
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {β α u u₁ : Idx → E} {f g₁ : E}

variable (r₀ : SpinSlice.Rotation m g Q N o k T) (w₀ : Motion m g Q U A F Z)
include r₀ w₀

theorem circular (j : Circular.Rates m g Q T f g₁) : f=0 ∧ g₁=0 := by
  obtain ⟨D,d,e⟩ := w₀.tangent
  have v : SpinSlice.Horizontal m g Q D := ⟨d,by rw [e,w₀.zero]⟩
  obtain ⟨a,t⟩ := Circle.reject m g r₀.n.nonzero (Z ∘ U)
  let X := Z ∘ U-a • Q
  have x₀ : X≠0 := sub_ne_zero.mpr (w₀.nonradial a)
  have i : Oval.weight m g Q X=0 := (Oval.sym m g Q X).trans t
  have u : Oval.weight m g (Z ∘ U) X=Oval.weight m g X X := by
    calc
      _ = Oval.weight m g (Z ∘ U-a • Q) X := by rw [minus,Oval.coeff,i,mul_zero,sub_zero]
      _ = _ := rfl
  obtain ⟨b,J,q,h⟩ := r₀.n.reduce (rotor o X)
  have w : SpinSlice.Horizontal m g Q J := by
    refine ⟨q,?_⟩
    rw [h,spinSub,spinScale,radial_spin,spin_rotor m g r₀.p.plane,i,zero_smul,smul_zero,sub_zero]
  have l : Sphere.spin m g (D ∘ Q) (J ∘ Q)=Oval.weight m g X X • o := by
    rw [h,spinSub,spinScale,spin_flip m g (D ∘ Q) Q,v.spin,neg_zero,smul_zero,sub_zero,
      spin_rotor m g (v.planar r₀.p),e,u]
  obtain ⟨b,b₀,y⟩ := correction r₀ v w l (Oval.positive m g x₀).ne'
  exact j.vanish v w b₀ y

theorem normal (y : Mixed.Curvature m g Q U N k) (l₀ : Sphere.spin m g Q U≠0) :
    AxesPlane.along o N=0 := by
  obtain ⟨e,b⟩ := circular r₀ w₀ (Circular.rates r₀ w₀ y l₀ rfl)
  exact Isotropy.perpendicular_normal r₀.p r₀.n r₀.dt r₀.tq rfl (sub_eq_zero.mp e) b

end
end Three.RotationGap
