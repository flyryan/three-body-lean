import TorqueProjection

/-! The sphere must have zero total energy and both projections of an amended acceleration must vanish. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E}
variable (v : Sheet m g Q U A F Z o)
variable (f : Form m g Q o a C)
include v f


def energy (m : Data) (g : ℝ →+* E) (Q U A : Idx → E) :=
  Oval.weight m g U U+2*Oval.weight m g A Q

def amended (m : Data) (g : ℝ →+* E) (Q A : Idx → E) (a : E) :=
  Oval.weight m g Q Q • A+(2*a*Oval.weight m g A Q) • Q

set_option maxHeartbeats 950000 in
theorem obstruction (e : Umbilic.Rigid g (energy m g Q U A)) :
    (a=0 ∨ energy m g Q U A=0) ∧ Oval.weight m g C (rotor o Q)≠0 ∧
    Oval.weight m g C (amended m g Q A a)=0 ∧
    Oval.weight m g C (rotor o (amended m g Q A a))=0 := by
  obtain ⟨z,j,l,D,d,p⟩ := helical v f
  have b : D ∘ A= (-(2:E)) • A+z • rotor o A := by
    obtain ⟨_,_,k,rfl⟩ := v.force
    exact covariance k d p
  have w := components (m:=m) d (v.still d) (f.fixed d) v.plane
    (show D ∘ Q=(1:E) • Q+z • rotor o Q by rw [one_smul,p])
  rw [one_mul,one_mul] at w
  have h := components (m:=m) d (v.still d) (f.fixed d)
    (show Sphere.Flat o A by
      rw [←v.u]; exact flat_change v.flow (v.still v.flow) (moved_flat v v.toMotion.velocity)) b
  simp only [neg_mul] at h
  have r := work (m:=m) d p b
  have k := size (m:=m) d p
  have t := first_projection d.law (Umbilic.pos v.axis)
    (Oval.positive m g (live v.toMotion.triangle)).ne' (nonzero v f)
    (applied d.law (v.still d) (v.still d)) (e _ d) k r w.1 w.2
    h.1 h.2 l (from_motion v f) f.kind
  refine ⟨t.2,nonzero v f,?_,?_⟩
  · rw [amended,right_add,right_coeff,right_coeff]
    exact t.1
  rw [amended,turns,right_add,right_coeff,right_coeff]
  exact other_projection d.law (f.scalar d.law) k r w.1 h.1 t.1 j

end
end Three.Torque
