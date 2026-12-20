import PlanarAllDegree

/-! A simultaneous statement in every degree and equality of real algebraic closures. -/
namespace Three.PlanarAll
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelList PlaneGap PlaneRead Filter Topology
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Frame.Axes n} {f g : Phase} {r : Snapshot} {j d : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}

def complete (m : Data) (h : ℝ) (ℓ n : V ℝ) (r : Snapshot) :=
  r ∈ slice m h ℓ n ∧ Trace.ideal m r = equationsOf (slice m h ℓ n)

theorem complete_of (l : compatible n ℓ) (v : r ∈ slice m h ℓ n) (a : ∀ N, controls m h ℓ n r N) :
    complete m h ℓ n r := by
  refine ⟨v,le_antisymm ?_ ?_⟩
  · intro f k
    obtain ⟨p,rfl⟩ := RealPhase.onto f
    exact a _ p le_rfl k
  · intro f k
    apply (Trace.at_time m r f).mpr
    intro j
    exact vanishing l k v (j+1) j (Nat.lt_succ_self _)

theorem all_degrees (m : Data) (h : ℝ) (l : compatible n ℓ) (A : Frame.Axes n) :
    widespread m h ℓ A (complete m h ℓ n) := by
  choose a b d using degree m h l
  apply (avoid l A b).mono
  intro w u z t
  exact complete_of l t.1 (fun i => d i z t.1 (u z t i))

theorem whole (p : complete m h ℓ n r) : Trace.hull m r = slice m h ℓ n := by
  refine Set.Subset.antisymm
    (fun _ u => ⟨Trace.level p.1.1 u,Trace.keep_plane p.1.1.1 p.1.2 _ u⟩) ?_
  intro z k
  exact ⟨k.1.1,fun _ x => (p.2 ▸ x : _ ∈ equationsOf (slice m h ℓ n)) _ ⟨z,k,rfl⟩⟩

end
end Three.PlanarAll
