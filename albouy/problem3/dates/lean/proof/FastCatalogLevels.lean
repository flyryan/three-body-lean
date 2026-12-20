import FastSeedFinal

/-! Every level with nonzero angular momentum and every prescribed compatible plane provides enough launches. -/
namespace Three.FastCatalog
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

theorem spatial_room (m : Data) (h : ℝ) (L : V ℝ) : Room (m.shell h L) := by
  intro A p g w
  have e : LevelChart.widespread m h L (fun z => ∀ i, observe (relative z) (A i) ≠ 0) :=
    LevelChart.avoid p
  obtain ⟨_,z,a,t,u⟩ := LevelChart.outside e w
  exact ⟨z,a.1,t,u⟩

theorem plane_room (m : Data) (h : ℝ) (i : PlaneGap.compatible N L) :
    Room (PlaneGap.slice m h L N) := by
  obtain ⟨a⟩ := Frame.axes N
  intro A p g w
  have e : PlaneRead.widespread m h L a (fun z => ∀ j, observe (relative z) (A j) ≠ 0) :=
    PlaneRead.avoid i a p
  obtain ⟨_,z,b,t,u⟩ := PlaneRead.outside i e w
  exact ⟨z,b.1,t,u⟩

theorem spatial (m : Data) (h : ℝ) (l : L ≠ 0)
    (w : ∀ i, c i ≠ 0) (e : Function.Injective c) : Generic m (m.shell h L) c :=
  FastSeed.generic (FastHead.spatial m h l) (m.shell_real h L).2.1 (spatial_room _ _ _) c w e

theorem planar (m : Data) (h : ℝ) (l : PlaneGap.compatible N L)
    (w : ∀ i, c i ≠ 0) (e : Function.Injective c) : Generic m (PlaneGap.slice m h L N) c :=
  FastSeed.generic (FastHead.planar m h l) (PlaneGap.properties m h l).1 (plane_room _ _ l) c w e

end
end Three.FastCatalog
