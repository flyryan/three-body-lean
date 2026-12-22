import CircleSpan

/-! A transverse angular component forces a radial tangent when the three side lengths satisfy an equation. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable (v : Motion m g Q U A F Z)
include v


lemma normal_force (n : narrow m g Q) (p : Oval.weight m g Q U=0) :
    normal m g Q A := by
  have t := congrArg Z (power v p)
  rw [metric_rate m v.vertical,v.force_fixed,v.vertical.law.zero] at t
  have z (X : Idx → E) : Oval.weight m g 0 X=0 := by
    rw [←zero_smul E X,Oval.coeff,zero_mul]
  rw [z,zero_add] at t
  have i := congrArg Z t
  rw [metric_rate m v.vertical,v.force_fixed,z,zero_add,v.vertical.law.zero] at i
  intro X x
  obtain ⟨a,b,h⟩ := pair v.triangle n v.zero v.zero_second v.tangent v.second
    v.active v.independent x.2 x.1
  exact perpendicular_pair t i h

theorem scaling (n : narrow m g Q) (c : constrained g Q) (l : across m g Q U) :
    Moves g Q Q := by
  by_contra e
  obtain ⟨a,t⟩ := modulo_radial v e v.force_spin
  have x := normal_position v n c l e
  have y := normal_force v n (paused v n c l e)
  apply v.not_central a
  apply sub_eq_zero.mp
  apply vanish _ t
  intro W w
  rw [minus,Oval.coeff,y W w,x W w,mul_zero,sub_zero]

end
end Three.Circle
