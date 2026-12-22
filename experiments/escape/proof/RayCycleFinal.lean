import RayCycleForce

/-! Moving a label preserves distinctness, collinearity and failure of centrality. -/
namespace Three.RayCycle
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RealPhase.Data.Restriction CycleMass
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {u₀ : Triple} {z : ℝ}

lemma move (h : target m v) : target (data m) (CycleTips.move v) := by
  refine ⟨?_,(CycleTips.normal v).trans h.2.1,?_⟩
  · intro i
    apply (length_pos_iff _).mpr
    have k (i) := (length_pos_iff _).mp (h.1 i)
    cases i
    · rw [CycleTips.first];exact k .y
    · rw [CycleTips.second];exact neg_ne_zero.mpr (k .z)
    rw [CycleTips.third];exact neg_ne_zero.mpr (k .x)
  rintro ⟨t,u⟩
  rw [force,←hom] at u
  have a := congrArg (fun p=>CycleTips.move (CycleTips.move p)) u
  simp only [cube] at a
  exact h.2.2 ⟨t,a⟩

end
end Three.RayCycle
