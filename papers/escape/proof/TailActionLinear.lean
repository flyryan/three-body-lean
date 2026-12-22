import TwinIntegralFinal

/-! A linear transformation preserving noncollision and commuting with the force. -/
namespace Three.TailAction
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve
variable {m : Data} {T : Point →ₗ[ℝ] Point} {v q b : Point} {g s t : ℝ} {H : Track}


structure Good (m : Data) (T : Point →ₗ[ℝ] Point) : Prop where
  apart : ∀ {v : Point}, Apart v → Apart (T v)
  force : ∀ v, T (A m v) = A m (T v)

def moveBy (T : Point →ₗ[ℝ] Point) (H : Track) : Track := fun i =>
  ⟨fun r => T (view H r) i,continuous_apply i |>.comp
    (T.continuous_of_finiteDimensional.comp (view_cont H))⟩

lemma read (T : Point →ₗ[ℝ] Point) (H : Track) (r : J) :
    view (moveBy T H) r = T (view H r) := rfl

lemma along (T : Point →ₗ[ℝ] Point) (v : Point) (H : Track) (r : J) :
    view (state (T v) (moveBy T H)) r = T (view (state v H) r) := by
  rw [TailChart.line,TailChart.line,read,map_add,map_smul]

lemma safe (a : Good m T) (p : Safe (state v H)) :
    Safe (state (T v) (moveBy T H)) := by
  intro r
  rw [along]
  exact a.apart (p r)

end
end Three.TailAction
