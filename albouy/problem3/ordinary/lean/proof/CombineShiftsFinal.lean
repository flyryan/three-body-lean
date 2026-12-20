import CombineShiftsEncode

/-! An injective leading term gives a family through every compatible physical launch. -/
namespace Three.CombineShifts
noncomputable section
open RealPhase TailFlight TailPair LaunchChart EndJump EndLoop FreeTangent Filter Topology
variable {m : Data} {k d ν : ℝ} {x v z : State}


variable {ι : Type} {Y : ι → State}

theorem family (P : ∀ i : ι, Variation m x (Y i)) (L : ι → Row) (S : Finset ι)
    (j : Function.Injective (assemble L Y S)) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ d ν, Scales m k d ν →
      Patch.family (EndShift.reachable m (launch m d ν x)) := by
  have h := eventually_nhdsWithin_iff.mp (perturb P L S j)
  filter_upwards [h] with k a d ν e
  have r : k ≠ 0 := by
    intro q
    have c := e.coupling
    rw [q,zero_mul,zero_mul] at c
    exact m.hG.ne' c
  obtain ⟨B,f,i⟩ := a r
  exact f.family i e

end
end Three.CombineShifts
