import CycleTipsLimit

/-! A nonconstant side comparison is preserved up to its labels. -/
namespace Three.CycleTips
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid ImpulseSieve CycleMass
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


def varies (I : Set ℝ) (p : ℝ → Triple) (i j : Edge) :=
  ∃ t∈I, RealPhase.dist (p t).pair i≠RealPhase.dist (p t).pair j

def separate (I : Set ℝ) (p : ℝ → Triple) :=
  varies I p .x .y ∧ varies I p .y .z ∧ varies I p .z .x

lemma separate.move (h : separate I p) : separate I (CycleMass.body ∘ p) := by
  have a (t : ℝ) : RealPhase.dist (CycleMass.body (p t)).pair .x = RealPhase.dist (p t).pair .y := by
    rw [Triple.dist_x,Triple.dist_y]
    rfl
  have c (t : ℝ) : RealPhase.dist (CycleMass.body (p t)).pair .y = RealPhase.dist (p t).pair .z := by
    rw [Triple.dist_y,Triple.dist_z, CycleMass.reverse]
    rfl
  have e (t : ℝ) : RealPhase.dist (CycleMass.body (p t)).pair .z = RealPhase.dist (p t).pair .x := by
    rw [Triple.dist_z,Triple.dist_x, CycleMass.reverse]
    rfl
  unfold separate varies
  simp only [Function.comp_apply,a,c,e]
  exact ⟨h.2.1,h.2.2,h.1⟩

lemma ordinary.apart (h : ordinary b) : Apart b :=
  fun i=>(length_pos_iff _).mpr (ImpulseGeometry.velocity_edges h.1 i)

end
end Three.CycleTips
