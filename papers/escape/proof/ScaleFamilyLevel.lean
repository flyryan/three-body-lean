import RealFibreFinal
import ScaleFinishFamily

/-! A test of one motion suffices to exclude preservation with finite real velocity sets. -/
namespace Three.ScaleFamily
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFinish Filter Topology
variable {m : Data} {q v : Point} {p : State} {r : Snapshot} {S : Set Snapshot}


def Covers (m : Data) (r : Snapshot) :=
  ∀ S : Set Snapshot, r ∈ S → m.Persists S →
    m.algebraicOnEnergy (m.energy r.1 r.2) S →
      WeakRank.level m r ⊆ S ∧ ¬finiteRates S

theorem covers (e : m.Valid r) (d : Single m r.1.pair r.2.pair) :
    Covers m r := by
  intro S y u a
  let T := {z : Snapshot | m.Valid z ∧ z ∈ S}
  have t : m.Persists T := by
    intro I p v g s k h i z
    exact ⟨Trace.valid g _ (Trace.holds i),u g h i z.2⟩
  have w := carries (m:=m) (S:=T) (r.1.admissible.mpr e.1) d
    (show m.restore (relative r) ∈ T by rw [m.restore_rel e]; exact ⟨e,y⟩) t
  rw [shellAt,m.centered_body e.2.1,m.centered_body e.2.2] at w
  have j : WeakRank.level m r ⊆ S := by
    obtain ⟨_,f,h⟩ := a
    intro z c
    apply (h z c.1).mpr
    exact ⟨c.2.1,fun i => w (fun q k => ((h q k.1).mp k.2).2 i) z c⟩
  exact ⟨j,RealFibre.no_finite j⟩

theorem typical (m : Data) (h : Apart q) :
    Typical (fun v => Covers m (m.restore (q,v))) := by
  apply (ScaleFinish.trace m h).mono
  intro v g
  apply covers
  · exact ⟨(m.body q).admissible.mp (by rwa [m.body_pair]),m.body_centered _,m.body_centered _⟩
  · simpa only [restore,m.body_pair]

end
end Three.ScaleFamily
