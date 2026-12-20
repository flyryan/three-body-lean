import FastOriginPlace

/-! The reference date need not belong to the motion. Only the actual sampled dates must belong. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

theorem distinct (e : Function.Injective b) :
    (∀ i, shift b i ≠ 0) ∧ Function.Injective (shift b) := by
  exact ⟨fun i l => Fin.succ_ne_zero i (e (sub_eq_zero.mp l)),
    fun _ _ d => Fin.succ_injective _ (e (sub_left_injective (by exact d)))⟩

theorem reindexing {s t : ℝ} (b : Fin (n+1) → ℝ) :
    Sampled.readings p v (s-b 0*t) b t =
      Fin.cons (p s,v s) (Sampled.readings p v s (shift b) t) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Sampled.readings]
  | succ i =>
    rw [Fin.cons_succ]
    simp only [Sampled.readings]
    rw [show s - b 0*t + b i.succ*t = s + shift b i*t by unfold shift;ring]

theorem admissible {s t : ℝ} (g : s ∈ I) (h : t ∈ Sampled.times I s (shift b)) :
    t ∈ Sampled.times I (s-b 0*t) b := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using g
  | succ i =>
    rw [show s - b 0*t + b i.succ*t = s + shift b i*t by unfold shift;ring]
    exact h i

theorem windows (H : Region m S) (u : m.Persists S) (j : Room S)
    (a : m.CartesianMotion I p v) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (r : equationsOf (Trace.arc I p v) = equationsOf S)
    (l : I.Nonempty) (e : Function.Injective b) :
    Windows I p v S b := by
  have T := all H u j a q r l (distinct e).1 (distinct e).2
  intro P
  refine ⟨?_,fun k s t g => k _ _ _ ((sample a q s b).stays t g)⟩
  intro h s t y i
  have d := (T (offset (b 0) P)).mp
  have o : ∀ s ∈ I, ∀ t ∈ Sampled.times I s (shift b),
      point s t (Fin.cons (p s,v s) (Sampled.readings p v s (shift b) t)) (offset (b 0) P) = 0 := by
    intro s g t k
    rw [offset_read, ←reindexing]
    exact h _ _ (admissible g k)
  simpa only [offset_read,add_sub_cancel_right] using d o (s+b 0*t) t y i

end
end Three.FastOrigin
