import EveryLevelDegree

/-! Countably many degrees account for all real coefficients together. -/
namespace Three.EveryLevel
noncomputable section
open RealPhase RealPhase.Data Filter Topology LevelChart
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


def complete (m : Data) (h : ℝ) (ℓ : V ℝ) (r : Snapshot) :=
  r ∈ m.shell h ℓ ∧ Trace.ideal m r = equationsOf (m.shell h ℓ)

theorem complete_of (v : r ∈ m.shell h ℓ) (a : ∀ n, controls m h ℓ r n) :
    complete m h ℓ r := by
  refine ⟨v,le_antisymm ?_ ?_⟩
  · intro f k
    obtain ⟨p,rfl⟩ := RealPhase.onto f
    exact a _ p le_rfl k
  · intro f k
    apply (Trace.at_time m r f).mpr
    intro j
    exact LevelList.flat k v (j+1) j (Nat.lt_succ_self _)

theorem all_degrees (m : Data) (h : ℝ) (l : ℓ ≠ 0) :
    widespread m h ℓ (complete m h ℓ) := by
  choose a b d using degree m h l
  apply (avoid b).mono
  intro w u z t
  exact complete_of t.1 (fun n => d n z t.1 (u z t n))

theorem one_launch (m : Data) (h : ℝ) (l : ℓ ≠ 0) :
    ∃ r, complete m h ℓ r := by
  obtain ⟨_,z,_,v⟩ := LevelChart.choose (all_degrees m h l)
  exact ⟨z,v⟩

theorem abundant (m : Data) (h : ℝ) (l : ℓ ≠ 0) :
    equationsOf {r | complete m h ℓ r} = equationsOf (m.shell h ℓ) := by
  have e : {r | complete m h ℓ r} = {r ∈ m.shell h ℓ | complete m h ℓ r} :=
    Set.ext fun _ => ⟨fun t => ⟨t.1,t⟩, fun t => t.2⟩
  rw [e,zariski (all_degrees m h l)]

end
end Three.EveryLevel
