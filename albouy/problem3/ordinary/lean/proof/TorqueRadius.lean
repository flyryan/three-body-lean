import TorquePair

/-! Orthogonality of the radius to every tangent change would make the acceleration central. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E}
variable (v : Sheet m g Q U A F Z o)
include v


theorem radius (h : ∀ X, Moves g Q X → Oval.weight m g Q X=0) : False := by
  obtain ⟨a,t⟩ := modulo_radial v.toMotion v.rigid v.toMotion.force_spin
  have y := normal_force v.toMotion (narrow_at v) (h U v.toMotion.velocity)
  apply v.toMotion.not_central a
  apply sub_eq_zero.mp
  apply vanish _ t
  intro X x
  rw [minus,Oval.coeff,y X x,h X x.1,mul_zero,sub_zero]

omit [IsStrictOrderedRing E] in
lemma from_motion (w : Form m g Q o a C) :
    Oval.weight m g C A=a*(Oval.weight m g A Q-
      (Oval.weight m g U U+2*Oval.weight m g A Q)) := by
  have l := ((w.tangents U).mp v.toMotion.velocity).2
  rw [Oval.lin,Oval.coeff] at l
  have t := congrArg F l
  rw [v.flow.law.add,prodD v.flow.law,w.scalar v.flow.law,
    metric_rate m v.flow,v.q,v.u,component v.flow (w.fixed v.flow),v.u,
    Oval.sym m g Q A,v.flow.law.zero] at t
  linear_combination t

end
end Three.Torque
