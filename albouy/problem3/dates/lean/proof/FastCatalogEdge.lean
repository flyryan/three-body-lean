import FastCatalogTests

/-! Any one of the observation slots must already detect all autonomous identities on its own. -/
namespace Three.FastCatalog
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

theorem edge (a : m.CartesianMotion I p v)
    (e : ∀ z ∈ S, m.Valid z) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (d : Full S (Sampled.times I s c) (Sampled.readings p v s c)) (i : Fin n) :
    equationsOf (Trace.arc I p v) = equationsOf S := by
  refine le_antisymm ?_ ?_
  · intro f k
    rintro _ ⟨r,b,rfl⟩
    have y : Vanishes S (Sampled.lift i f) := by
      apply d.covers
      intro t j
      rw [FastGrid.block _ i ((sample a q s c).valid t j i)]
      exact (Trace.on_arc.mp k) _ (j i)
    have g := y (fun _ => r) (fun _ => b)
    rwa [FastGrid.block _ i (e r b)] at g
  intro f k
  rw [Trace.on_arc]
  exact fun t j => k _ ⟨_,q t j,rfl⟩

theorem obstruction (a : m.CartesianMotion I p v) (j : s ∈ I)
    (k : (p s,v s) ∈ m.shell h L)
    (d : Full (m.shell h L) (Sampled.times I s c) (Sampled.readings p v s c))
    (i : Fin n) : L ≠ 0 := by
  apply LevelCriterion.nonzero a j k
  have e : ∀ z ∈ m.shell h L, m.Valid z := fun _ g => g.1
  have q : ∀ t ∈ I, (p t,v t) ∈ m.shell h L := fun _ u => (m.shell_real h L).2.1 a j u k
  rw [cart_comap (Trace.valid a),cart_comap e,edge a e q d i]

end
end Three.FastCatalog
