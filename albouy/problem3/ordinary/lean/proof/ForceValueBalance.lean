import SphereSliceFinal

/-! Substitute any tangent with the prescribed angular momentum. -/
namespace Three.ForceValue
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}
  {H₀ : Subfield E} {ψ : RealPhase.Data.Restriction.R →+* E} {p : RealPhase.Data.Restriction.R}


lemma change (v : Motion m g Q U A F Z) (n : FullNormal.Normal m g Q N)
    (y : Mixed.Curvature m g Q U N k) (d : Delta g D)
    (e : D ∘ Q=W) (h : Sphere.spin m g Q W=Sphere.spin m g Q U) :
    Oval.weight m g (F ∘ N) U-Oval.weight m g (D ∘ N) W =
      k*(Oval.weight m g U U-Oval.weight m g W W) := by
  let G := fun a => F a-D a
  have i : Delta g G := v.flow.sub d
  have u : G ∘ Q=U-W := by rw [←v.q,←e];rfl
  have l : Sphere.spin m g Q (G ∘ Q)=0 := by rw [u,spinSub,h,sub_self]
  have b := y.mixed i l
  have a := y.horizontal i l _ ⟨⟨G,i,rfl⟩,l⟩
  have r := n.exchange v.flow d
  rw [v.q,e] at r
  have t : G ∘ N=F ∘ N-D ∘ N := rfl
  rw [u,t,minus] at b
  rw [u,t,minus,right_sub,right_sub,right_sub,minus,minus,
    Oval.sym m g U W] at a
  rw [minus] at b
  linear_combination 2*b-a-r

theorem balance (v : Motion m g Q U A F Z) (n : FullNormal.Normal m g Q N)
    (y : Mixed.Curvature m g Q U N k) (d : Delta g D)
    (e : D ∘ Q=W) (h : Sphere.spin m g Q W=Sphere.spin m g Q U) :
    Oval.weight m g (N-(2*k) • Q) A=
    k*Oval.weight m g W W-Oval.weight m g (D ∘ N) W-k*Torque.energy m g Q U A := by
  have a := change v n y d e h
  have b := congrArg F (n.orthogonal v.velocity)
  rw [metric_rate m v.flow,v.u,v.flow.law.zero] at b
  rw [minus,Oval.coeff,Torque.energy,Oval.sym m g Q A]
  linear_combination b-a

end
end Three.ForceValue
