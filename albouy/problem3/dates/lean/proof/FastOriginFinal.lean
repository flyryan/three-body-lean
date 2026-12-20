import FastOriginOnly

/-! The two-variable test requires no exceptional set of reference dates. A single autonomous arc can handle every real list of distinct rates. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

/-- With a movable reference date, even a zero rate is allowed. Exactly the
original Cartesian determining arcs work, and no rate may be repeated. -/
theorem spatial (a : m.CartesianMotion I p v) (i : s ∈ I)
    (k : (p s,v s) ∈ m.shell h L) (b : Fin (n+1) → ℝ) :
    Windows I p v (m.shell h L) b ↔ Function.Injective b ∧
      cartEquations (Trace.arc I p v) = cartEquations (m.shell h L) := by
  have q : ∀ t ∈ I, (p t,v t) ∈ m.shell h L := fun _ u => (m.shell_real h L).2.1 a i u k
  have z : ∀ x ∈ m.shell h L, m.Valid x := fun _ w => w.1
  constructor
  · intro d
    refine ⟨repeats a z q (FastCatalog.wide_space m h L) d,?_⟩
    rw [cart_comap (Trace.valid a),cart_comap z,reflects a z q d]
  rintro ⟨l,e⟩
  have j := LevelCriterion.nonzero a i k e
  have g := (LevelCriterion.arc a i k).mpr e
  exact windows (FastHead.spatial m h j) (m.shell_real h L).2.1
    (FastCatalog.spatial_room m h L) a q (g.2.2.1 a i rfl).1 ⟨s,i⟩ l

/-- The same equivalence on a fixed plane, for zero as well as nonzero spin. -/
theorem planar (l : PlaneGap.compatible N L) (a : m.CartesianMotion I p v)
    (i : s ∈ I) (k : (p s,v s) ∈ PlaneGap.slice m h L N) (b : Fin (n+1) → ℝ) :
    Windows I p v (PlaneGap.slice m h L N) b ↔
      Function.Injective b ∧ PlanarAll.Physical m h L N (p s,v s) := by
  have u := (PlaneGap.properties m h l).1
  have q : ∀ t ∈ I, (p t,v t) ∈ PlaneGap.slice m h L N := fun _ w => u a i w k
  have z : ∀ x ∈ PlaneGap.slice m h L N, m.Valid x := fun _ w => w.1.1
  constructor
  · intro d
    refine ⟨repeats a z q (FastCatalog.wide_plane m h l) d, (PoleFlat.same l a i k).mp ?_⟩
    have j : Trace.arc I p v ⊆ PlaneGap.slice m h L N := by
      rintro _ ⟨t,w,rfl⟩
      exact q t w
    exact (PoleTime.explicit a j z (PoleFlat.no_clock m h l)).mpr (reflects a z q d)
  rintro ⟨g,e⟩
  exact windows (FastHead.planar m h l) u (FastCatalog.plane_room m h l)
    a q (e.2.2.2.1 a i rfl).2.1 ⟨s,i⟩ g

end
end Three.FastOrigin
