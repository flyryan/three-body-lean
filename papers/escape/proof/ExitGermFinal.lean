import ExitGermGraph

/-! Differentiate all ordinary functions on a tail in one field. -/
namespace Three.ExitGerm
noncomputable section
open Filter Topology Set ExitLift 
variable {f g h p q : ℝ → ℝ} {s t : ℝ}


theorem extend : ∃ D, Clock k D time ∧
    ∀ {f g : ℝ → ℝ},along f g → D (put f)=put g := by
  obtain ⟨D,l,z⟩:=jet.total
  exact ⟨D,⟨l,z _ _ tick,fun x=>z _ _ (constant x)⟩,
    fun {f g} h=>z _ _ ⟨f,g,h,rfl,rfl⟩⟩

end
end Three.ExitGerm
