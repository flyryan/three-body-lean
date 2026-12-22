import LevelCriterionOnly

/-! Detection at a launch, or on a single ordinary arc, is equivalent to the algebraic hull being the whole level. -/
namespace Three.LevelCriterion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame EveryLevel LevelChart
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


theorem hull (k : r ∈ m.shell h ℓ) :
    Physical m h ℓ r ↔ Trace.hull m r = m.shell h ℓ := by
  refine ⟨fun a => ?_, fun e => physical ⟨k,?_⟩⟩
  · exact Set.Subset.antisymm (Trace.level k)
      (a.2.2.2 _ (Trace.seed k.1) (Trace.persistent m r) (Trace.closed k)).1
  rw [←Trace.equations k.1,e]

theorem arc (a : m.CartesianMotion I Q V₀) (j : s ∈ I)
    (k : (Q s,V₀ s) ∈ m.shell h ℓ) :
    Physical m h ℓ (Q s,V₀ s) ↔
      cartEquations (Trace.arc I Q V₀) = cartEquations (m.shell h ℓ) := by
  refine ⟨fun b => (b.2.2.1 a j rfl).2,fun e => ?_⟩
  have g := nonzero a j k e
  rw [hull k]
  by_contra v
  exact (Thin.flight g a j k).mpr ((Thin.characterize g k).mp v) e

theorem level_iff (k : r ∈ m.shell h ℓ) :
    Physical m h ℓ r ↔ ℓ ≠ 0 ∧
      ¬∃ S ∈ Thin.catalogue m h ℓ, r ∈ S := by
  constructor
  · intro p
    exact ⟨necessary p,fun u => (Thin.characterize (necessary p) k).mpr u ((hull k).mp p)⟩
  rintro ⟨l,v⟩
  exact (hull k).mpr (by by_contra e;exact v ((Thin.characterize l k).mp e))

theorem height (a : m.CartesianMotion I Q V₀) (j : s ∈ I)
    (k : (Q s,V₀ s) ∈ m.shell h ℓ) :
    Physical m h ℓ (Q s,V₀ s) ↔ (cartEquations (Trace.arc I Q V₀)).height = 4 := by
  rw [arc a j k]
  constructor
  · intro e
    rw [e,(m.shell_real h ℓ).2.2.2.2]
  intro v
  by_cases l : ℓ = 0
  · have u := (Trace.arc_zero a j (k.2.2.trans l)).2
    rw [v] at u
    norm_num at u
  rcases Trace.arc_nonzero a j (k.2.2.trans_ne l) with ⟨d,_⟩|g
  · rwa [k.2.1,k.2.2] at d
  rw [v] at g
  norm_num at g

end
end Three.LevelCriterion
