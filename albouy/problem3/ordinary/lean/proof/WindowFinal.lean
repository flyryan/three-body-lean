import WindowPhysicalJets

/-! An optimal test for a finite independent family at almost every ordinary time, and a uniform finite test for all starts. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {m : Data} {I K : Set ℝ} {p v : ℝ → Triple} {s t : ℝ}
  {ι : Type} [Fintype ι] {F : ι → Phase} {n : ℕ} {f : Phase}


def test (I : Set ℝ) (p v : ℝ → Triple) (F : ι → Phase) (s : ℝ) (n : ℕ) :=
  ∀ u : ι → ℝ,
    (∀ j<n, iteratedDeriv j (along p v (blend sc F u)) s=0) ↔
    ∀ t∈I, along p v (blend sc F u) t=0

lemma test_iff (c : m.CartesianMotion I p v) (j : s∈I) :
    test I p v F s n ↔
    sufficient m.derivative (point p v s) sc F (equationsOf (arc I p v)) n := by
  unfold test sufficient quiet
  simp_rw [actual c j,on_arc]
  rfl

theorem any_launch (m : Data) (F : ι → Phase) :
    ∃ n, ∀ (I : Set ℝ) (p v : ℝ → Triple), m.CartesianMotion I p v →
      ∀ s∈I, test I p v F s n := by
  let := phase_noetherian
  obtain ⟨n,b⟩ := uniform (B:=ℝ) m.law sc m.Dconst F
  refine ⟨n,?_⟩
  intro J q w c s e
  rw [test_iff c e,exact_ideal c e]
  exact b (point q w s)

theorem typical (c : m.CartesianMotion I p v) (j : s∈I) (F : ι → Phase) :
    ∃ b : Phase, b∉equationsOf (arc I p v) ∧
      (∀ K, IsCompact K → K ⊆ I → {t∈K | along p v b t=0}.Finite) ∧
      ∀ t∈I, along p v b t≠0 → test I p v F t (Fintype.card ι) := by
  obtain ⟨b,u,e⟩ := generic c j F
  exact ⟨b,u,fun _ => finite c u,fun _ k y => (test_iff c k).mpr (e _ k y)⟩

theorem sharp (c : m.CartesianMotion I p v) (j : s∈I)
    (h : separates sc F (equationsOf (arc I p v))) :
    (∀ t∈I, ∀ n, test I p v F t n → Fintype.card ι≤n) ∧
    ∀ K, IsCompact K → K ⊆ I →
      {t∈K | ¬∀ n, test I p v F t n ↔ Fintype.card ι≤n}.Finite := by
  have b := fun t (k : t∈I) n (a : test I p v F t n) =>
    lower c k h ((test_iff c k).mp a)
  refine ⟨b,?_⟩
  intro K k e
  obtain ⟨f,_,w,a⟩ := typical c j F
  apply (w K k e).subset
  rintro t ⟨y,z⟩
  refine ⟨y,?_⟩
  by_contra r
  apply z
  intro n
  refine ⟨b t (e y) n,?_⟩
  intro l
  rw [test_iff c (e y)]
  exact nested l m.law (exact_ideal c (e y)) ((test_iff c (e y)).mp (a t (e y) r))

end
end Three.Window
