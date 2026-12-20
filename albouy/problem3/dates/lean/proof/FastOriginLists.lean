import FastOriginZero
import Mathlib.Topology.Algebra.Module.Cardinality

/-! For any specified countable catalogue, the exceptions can be collected before choosing the origin. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

theorem simultaneous (H : Region m S) (u : m.Persists S) (j : Room S)
    (a : m.CartesianMotion I p v) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (r : equationsOf (Trace.arc I p v) = equationsOf S)
    (w : ∀ i l, rates i l ≠ 0) (e : ∀ i, Function.Injective (rates i)) :
    {s ∈ I | ¬∀ i, Complete m S (rates i) (p s,v s)}.Countable := by
  apply Set.Countable.mono _ (Set.countable_iUnion (fun i => except H u j a q r (w i) (e i)))
  intro s b
  by_contra d
  exact b.2 fun i => Classical.byContradiction fun g => d (mem_iUnion.mpr ⟨i,b.1,g⟩)

theorem inside {A : Set ℝ} (a : A.Countable) (i : IsOpen I) (l : I.Nonempty) :
    ∃ s ∈ I, s ∉ A := by
  obtain ⟨s,d,b⟩ := (a.dense_compl ℝ).inter_open_nonempty I i l
  exact ⟨s,d,b⟩

theorem criterion (H : Region m S) (u : m.Persists S) (j : Room S)
    (a : m.CartesianMotion I p v) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (l : I.Nonempty) (w : ∀ i, b i ≠ 0) (e : Function.Injective b) :
    equationsOf (Trace.arc I p v) = equationsOf S ↔
    {s ∈ I | ¬Full S (Sampled.times I s b) (Sampled.readings p v s b)}.Countable := by
  constructor
  · intro r
    apply Set.Countable.mono _ (except H u j a q r w e)
    intro t d
    exact ⟨d.1,fun g => d.2 (g a d.1 rfl)⟩
  intro g
  obtain ⟨t,i,d⟩ := inside g a.op l
  exact FastCatalog.edge a H.valid q (s:=t) (c:=b)
    (Classical.byContradiction fun k => d ⟨i,k⟩) 0

end
end Three.FastOrigin
