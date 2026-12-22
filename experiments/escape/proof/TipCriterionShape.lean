import RayOutcomeFinal

/-! Unify all distinct noncentral limiting velocities by their acceleration at unit coupling. -/
namespace Three.TipCriterion
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle ImpulseSieve
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


def Entry (m : Data) (b : Point) : Prop :=
  Apart b ∧ ¬∃ a : ℝ, PathForce.A m b=a • b

lemma equal (m : Data) (h : speed b .x=speed b .y ∧ speed b .y=speed b .z) :
    PathForce.A m b=(-(m.mass*(RealPhase.dist b .x)⁻¹^3)) • b := by
  have y : RealPhase.dist b .y=RealPhase.dist b .x := congrArg Real.sqrt h.1.symm
  have z : RealPhase.dist b .z=RealPhase.dist b .x := congrArg Real.sqrt (h.1.trans h.2).symm
  funext i
  cases i <;>
    simp only [id_eq,PathForce.A,PathForce.coeff,PathForce.axis,PathForce.component,Sum.elim_inl,
      Sum.elim_inr,leftMass,rightMass,y,z,at_x,at_y,at_z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      RealPhase.Data.mass] <;> ring

theorem Entry.split (h : Entry m b) : CycleTips.ordinary b ∨ RayCycle.target m b := by
  by_cases a : pole b=0
  · exact Or.inr ⟨h.1,a,h.2⟩
  exact Or.inl ⟨a,fun f=>h.2 ⟨_,equal m f⟩⟩

end
end Three.TipCriterion
