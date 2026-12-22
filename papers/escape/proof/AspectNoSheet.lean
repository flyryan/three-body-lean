import AspectImpossible

/-! Excluding the planar sheet by normalization and specialization. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}
variable (v : Sheet m g Q U A F Z o)
include v


theorem no_form (u : Form m g Q o a C)
    (w : Oval.weight m g C (rotor o Q)≠0)
    (h : Oval.weight m g C (amended m g Q A a)=0)
    (j : Oval.weight m g C (rotor o (amended m g Q A a))=0) : False := by
  have l : Sphere.Flat o A := by
    rw [←v.u]
    exact flat_change v.flow (v.still v.flow) (moved_flat v v.toMotion.velocity)
  have b : Sphere.Flat o (amended m g Q A a) :=
    flat_add (flat_scale l _) (flat_scale v.plane _)
  obtain ⟨s,t,e,q,n,p⟩ := proportional v.axis u b w h j
  obtain ⟨r,f,y,k⟩ := v.force
  obtain ⟨z,i⟩ := separate v y
  obtain ⟨d,c,a₀⟩ := normalize y
  have h₁ : Umbilic.Rigid g a := fun _ D => u.scalar D.law
  apply impossible m u.kind h₁ e q n z i
  obtain ⟨x₁,y₁⟩ := rows d m g a
  rw [test,sub_eq_zero,←x₁,←y₁,a₀,scale_projection]
  rw [k] at p
  exact proportional_scale p _

theorem no_sheet (e : Umbilic.Rigid g (energy m g Q U A)) : False := by
  obtain ⟨a,C,u⟩ := Round.profile v
  obtain ⟨_,w,h,j⟩ := Torque.obstruction v u e
  exact no_form v u w h j

end
end Three.Aspect
