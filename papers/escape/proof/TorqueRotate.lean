import TorqueRadius

/-! A pure rotation cannot be tangent everywhere, so there is a mixed rotation and dilation. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E}
variable (v : Sheet m g Q U A F Z o)
variable (f : Form m g Q o a C)
include v f


lemma nonzero : Oval.weight m g C (rotor o Q)≠0 := by
  intro y
  have t := (f.tangents (rotor o Q)).mpr ⟨planar o Q,by
    rw [Oval.lin,Oval.coeff,perpendicular,y,mul_zero,add_zero]⟩
  obtain ⟨D,d,k⟩ := t
  have z := congrArg D y
  rw [component d (f.fixed d),rotor_change d.law,v.still d,turn_zero,zero_add,k,
    double_rotor v.plane,right_coeff,d.law.zero] at z
  have r := (mul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr (Umbilic.pos v.axis).ne')
  have b : ∀ Y, Moves g Q Y → Oval.weight m g C Y=0 := by
    rintro _ ⟨J,j,rfl⟩
    have i := congrArg J r
    rwa [component j (f.fixed j),j.law.zero] at i
  have e := f.offset
  rw [Oval.lin,Oval.coeff,r,add_zero] at e
  apply radius v
  intro X x
  have w := ((f.tangents X).mp x).2
  rw [Oval.lin,Oval.coeff,b X x,add_zero] at w
  exact (mul_eq_zero.mp w).resolve_left (left_ne_zero_of_mul e)

lemma helical :
    ∃ z : E, z≠0 ∧ z*Oval.weight m g C (rotor o Q)=
      -(Oval.weight m g C Q+a*Oval.weight m g Q Q) ∧
      ∃ D, Delta g D ∧ D ∘ Q=Q+z • rotor o Q := by
  let t := Oval.weight m g C Q+a*Oval.weight m g Q Q
  let b := Oval.weight m g C (rotor o Q)
  have i : b≠0 := nonzero v f
  have x : t≠0 := by
    dsimp only [t]
    rw [add_comm,←Oval.coeff,←Oval.lin]
    exact f.offset
  have p := div_mul_cancel₀ (-t) i
  refine ⟨-t/b,div_ne_zero (neg_ne_zero.mpr x) i,p,?_⟩
  apply (f.tangents _).mpr
  refine ⟨flat_add v.plane (flat_scale (planar _ _) _),?_⟩
  rw [Oval.lin,Oval.coeff,right_add,right_add,right_coeff,right_coeff,perpendicular]
  dsimp only [t,b] at p ⊢
  linear_combination p

end
end Three.Torque
