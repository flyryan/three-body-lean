import SliceRatesAxes

/-! The zero-length case forces the rotationally invariant alternative. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}

variable (f : Slice.Shape m g Q N o t P B I x s)
include f

theorem radial (v : Motion m g Q U A F Z) (y : Mixed.Curvature m g Q U N k)
    (p : P=0) : s=0 ∧ k=1 ∧ x=0 := by
  obtain ⟨D,d,q⟩ := v.tangent
  have h := f.p.horizontal v.zero
  have e : Oval.weight m g Q (Z ∘ U)=0 := by
    have a := f.n.orthogonal v.tangent
    rw [n_pair f h,f.tq,rotation_work,v.zero,dot_zero,p,Oval.sym m g 0 (Z ∘ U),
      right_zero,mul_zero,sub_zero,sub_zero] at a
    exact a
  have j : allowed m g Q (rotor o (Z ∘ U)) := by
    constructor
    · apply (f.n.tangent _).mpr
      rw [n_pair f (planar _ _),f.tq,isometry m g f.p.axis f.p.plane,e,
        Oval.sym m g Q (rotor o _),rotation_work,spin_flip m g (Z ∘ U) Q,v.zero,neg_zero,dot_zero,p,
        Oval.sym m g 0 _,right_zero,mul_zero,sub_zero,sub_zero]
    rw [spin_rotor m g f.p.plane,e,zero_smul]
  have w := f.p.stationary d (q.symm ▸ h)
  have z : Sphere.spin m g Q (D ∘ Q)=0 := q.symm ▸ v.zero
  have a := horizontal f y d w z h ⟨v.tangent,v.zero⟩
  have b := horizontal f y d w z (planar _ _) j
  have u := (Oval.positive m g v.active).ne'
  rw [p,zeroV d.law,right_zero,t_rate f d w,q,Oval.sym m g (rotor o _) _,
    Torque.perpendicular,mul_zero,sub_zero] at a
  rw [p,zeroV d.law,right_zero,t_rate f d w,q,Torque.perpendicular,
    isometry m g f.p.axis h, mul_zero,zero_sub,eq_comm,neg_eq_zero] at b
  have r := f.pp
  rw [p,right_zero] at r
  exact ⟨(mul_eq_zero.mp b).resolve_right u,
    (sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_right u)).symm,
    (mul_eq_zero.mp r.symm).resolve_right (Slice.pos f).ne'⟩

end
end Three.SliceRates
