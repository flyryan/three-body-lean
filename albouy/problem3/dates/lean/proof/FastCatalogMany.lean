import FastCatalogLevels

/-! Any countable collection of distinct nonzero rate lists has simultaneous typical launches. -/
namespace Three.FastCatalog
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

/-- A single launch works on every ordinary open arc through it for
each finite list separately. The lists may use different numbers of samples. -/
def All (m : Data) (S : Set Snapshot) (rates : ∀ i, Fin (k i) → ℝ) (z : Snapshot) :=
  z ∈ S ∧ (∃ I p v, (0:ℝ) ∈ I ∧ (p 0,v 0) = z ∧ m.CartesianMotion I p v) ∧
    ∀ i, Complete m S (rates i) z

omit [Countable ι] in
theorem combine (H : Region m S) (u : m.Persists S)
    (y : ∀ i, Generic m S (rates i)) :
    ∃ F : ι × ℕ → Phase, (∀ i, F i ∉ equationsOf S) ∧
      ∀ z ∈ S, (∀ i, observe (relative z) (F i) ≠ 0) → All m S rates z := by
  choose A w d using y
  refine ⟨fun i => A i.1 i.2,fun i => w _ _,?_⟩
  intro z v q
  obtain ⟨I,p,V,j,g,b,_⟩ := local_run H u v
  exact ⟨v,⟨I,p,V,j,g,b⟩,fun i => d i z v (fun l => q (i,l))⟩

theorem catalog (m : Data) (h : ℝ) (l : L ≠ 0)
    (rates : ∀ i, Fin (k i) → ℝ) (w : ∀ i j, rates i j ≠ 0)
    (e : ∀ i, Function.Injective (rates i)) :
    LevelChart.widespread m h L (All m (m.shell h L) rates) := by
  obtain ⟨F,f,d⟩ := combine (rates:=rates) (FastHead.spatial m h l)
    (m.shell_real h L).2.1 (fun i => spatial _ _ l (w i) (e i))
  exact (LevelChart.avoid f).mono fun _ p z v => d z v.1 (p z v)

theorem plane_catalog (m : Data) (h : ℝ) (l : PlaneGap.compatible N L) (A : Frame.Axes N)
    (rates : ∀ i, Fin (k i) → ℝ) (w : ∀ i j, rates i j ≠ 0)
    (e : ∀ i, Function.Injective (rates i)) :
    PlaneRead.widespread m h L A (All m (PlaneGap.slice m h L N) rates) := by
  obtain ⟨F,f,d⟩ := combine (rates:=rates) (FastHead.planar m h l)
    (PlaneGap.properties m h l).1 (fun i => planar _ _ l (w i) (e i))
  exact (PlaneRead.avoid l A f).mono fun _ p z v => d z v.1 (p z v)

end
end Three.FastCatalog
