import ScaleFinishTrace

/-! No proper preserved algebraic family on the level can contain a typical launch. -/
namespace Three.ScaleFinish
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open ScaleRay ScaleField Sampled ImpulseBridge
variable {m : Data} {q v : Point} {z : State} {n : ℕ} {c : Fin n → ℝ}

variable {S : Set Snapshot}

theorem carries (h : Apart q) (u : Single m q v) (y : m.restore (q,v) ∈ S)
    (p : m.Persists S) : cartEquations S ≤ cartEquations (shellAt m (q,v)) := by
  obtain ⟨I,Q,V,j,a,b,g⟩ := through m h v
  have e : (Q 0,V 0) = m.restore (q,v) := by
    rw [restore,←a,←b,m.centered_body (g.center 0 j),m.centered_body (g.velocity 0 j)]
  rw [←(u g j a b).2]
  rintro f t _ ⟨k,d,rfl⟩
  exact t _ (p g j d (e.symm ▸ y))

theorem rigid (h : Apart q) (u : Single m q v) (y : m.restore (q,v) ∈ S)
    (p : m.Persists S) (s : S ⊆ shellAt m (q,v))
    (a : m.algebraicOnEnergy (m.energy (m.body q) (m.body v)) S) :
    S = shellAt m (q,v) := by
  apply Set.Subset.antisymm s
  by_contra g
  obtain ⟨f,d,j⟩ := extra_of_closed (m:=m) ⟨s,g⟩ a
  exact j (carries h u y p d)

theorem rigidity (m : Data) (h : Apart q) :
    Typical fun v => ∀ S : Set Snapshot, m.restore (q,v) ∈ S → m.Persists S →
      S ⊆ shellAt m (q,v) → m.algebraicOnEnergy (m.energy (m.body q) (m.body v)) S →
      S = shellAt m (q,v) :=
  (trace m h).mono (fun _ a _ => rigid h a)

end
end Three.ScaleFinish
