import CombineShiftsSum

/-! Full rank of the leading term persists throughout a punctured neighborhood. -/
namespace Three.CombineShifts
noncomputable section
open RealPhase TailFlight TailPair LaunchChart EndJump EndLoop FreeTangent Filter Topology
variable {m : Data} {k d ν : ℝ} {x v z : State}


theorem stable {B : ℝ → Mat} {D : Mat} (e : B 0=0) (d : HasDerivAt B D 0)
    (j : Function.Injective D) :
    ∀ᶠ k in 𝓝[≠] (0:ℝ), Function.Injective (B k) := by
  have t : Tendsto (fun k : ℝ => k⁻¹ • B k) (𝓝[≠] 0) (𝓝 D) := by
    simpa only [zero_add,e,sub_zero] using d.tendsto_slope_zero
  have o : IsOpen {L : Mat | Function.Injective L} := ContinuousLinearMap.isOpen_injective
  have r : ∀ᶠ L : Mat in 𝓝 D, Function.Injective L := o.eventually_mem j
  filter_upwards [t.eventually r] with k h a b u
  apply h
  change k⁻¹ • B k a = k⁻¹ • B k b
  rw [u]

variable {ι : Type} {Y : ι → State}

theorem perturb (P : ∀ i : ι, Variation m x (Y i)) (L : ι → Row) (S : Finset ι)
    (j : Function.Injective (assemble L Y S)) :
    ∀ᶠ k in 𝓝[≠] (0:ℝ), ∃ B : Mat, Disk m k x B ∧ Function.Injective B := by
  have a := stable (matrix_zero P L S) (matrix_rate P L S) j
  filter_upwards [a,(composed P L S).filter_mono nhdsWithin_le_nhds] with k n e
  exact ⟨_,e,n⟩

end
end Three.CombineShifts
