import FastCatalogMany

/-! Variation of a measured coordinate rules out a trivial target. -/
namespace Three.FastCatalog
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

def Wide (S : Set Snapshot) :=
  ∃ f : Phase, ∃ z ∈ S, ∃ w ∈ S, observe (relative z) f ≠ observe (relative w) f

theorem vary {n : ℕ} {a : Fin n → ℝ} {U : Set (Fin n → ℝ)} (o : U ∈ 𝓝 a) :
    ∃ b ∈ U, ∀ i, a i ≠ b i := by
  have c : ContinuousAt (fun y : ℝ => fun i => a i+y) 0 := by fun_prop
  have u : ∀ᶠ y in 𝓝 (0:ℝ), (fun i => a i+y) ∈ U := c (by simpa using o)
  have u' : ∀ᶠ y in 𝓝[≠] (0:ℝ), (fun i => a i+y) ∈ U := u.filter_mono nhdsWithin_le_nhds
  obtain ⟨y,v,i⟩ := (u'.and (show ∀ᶠ y in 𝓝[≠] (0:ℝ), y ≠ 0 from self_mem_nhdsWithin)).exists
  refine ⟨_,v,?_⟩
  intro j e
  exact (show y ≠ 0 from i) (by linarith)

theorem wide_space (m : Data) (h : ℝ) (L : V ℝ) : Wide (m.shell h L) := by
  obtain ⟨w,o⟩ := LevelChart.feasible_open m h L
  obtain ⟨v,p,q⟩ := vary o
  obtain ⟨r,a⟩ := mem_of_mem_nhds o
  obtain ⟨s,b⟩ := p
  exact ⟨Frame.full m 0,r,a.1,s,b.1,by rw [a.2.2.2,b.2.2.2]; exact q 0⟩

theorem wide_plane (m : Data) (h : ℝ) (l : PlaneGap.compatible N L) :
    Wide (PlaneGap.slice m h L N) := by
  obtain ⟨A⟩ := Frame.axes N
  obtain ⟨w,o⟩ := PlaneRead.room m h l A
  obtain ⟨v,p,q⟩ := vary o
  obtain ⟨r,a⟩ := PlaneRead.realized l (mem_of_mem_nhds o)
  obtain ⟨s,b⟩ := PlaneRead.realized l p
  refine ⟨Frame.flat m A 0,r,a.1,s,b.1,?_⟩
  change PlaneRead.readings (Frame.flat m A) r 0 ≠ PlaneRead.readings (Frame.flat m A) s 0
  rw [a.2.2.2,b.2.2.2]
  exact q 0

end
end Three.FastCatalog
