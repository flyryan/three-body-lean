import SpinRangeAll

/-! Every magnitude except for a countable set of products. Explicit guarantee over each input field. -/
namespace Three.SpinRange
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField SpinEnergy ImpulseSpan Filter Topology
variable {m : Data} {K : Subfield ℝ} {d h w x u : ℝ} {k : ℕ}


theorem magnitudes (m : Data) {D : Set ℝ} (l : D.Countable) :
    ∃ T : Set ℝ, T.Countable ∧ ∀ h w, 0 < w → h*w ∉ T →
      SolvedMagnitude m D h w := by
  choose T a t using fun k => SpinEnergy.generic (passes m k) l
  refine ⟨⋃ k, T k,Set.countable_iUnion a,?_⟩
  intro h w u j
  obtain ⟨k,v⟩ := range m h u
  exact t k h w v (fun i => j (Set.mem_iUnion.mpr ⟨k,i⟩))

theorem field (b : ScaleScalar.Mass K m) (u : 0 < w)
    (t : Transcendental K (h*w)) : SolvedMagnitude m (K : Set ℝ) h w := by
  obtain ⟨k,j⟩ := range m h u
  exact SpinEnergy.explicit b (geometry K k) (passes m k) j t

theorem algebraic (b : ScaleScalar.Mass ScaleScalar.A m) (u : 0 < w)
    (t : Transcendental ℚ (h*w)) :
    SolvedMagnitude m (ScaleScalar.A : Set ℝ) h w :=
  field b u (ScaleScalar.irrational t)

end
end Three.SpinRange
