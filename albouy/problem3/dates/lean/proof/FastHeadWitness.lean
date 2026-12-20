import FastHeadRegion

/-! Selecting a specialization where the denominator is a nonzero polynomial. -/
namespace Three.FastHead
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid MvPolynomial
variable {m : Data} {n : ℕ} {b : Fin (n+1) → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {x : ℝ → Block n} {F G P Q : Code (n+1)} {l r d : ℝ}
variable {z : Snapshot} {t : ℝ}

theorem join (p : z ∈ S) {r : Block n} (q : On S r) : On S (Fin.cons z r) := by
  intro i
  cases i using Fin.cases with
  | zero => rwa [Fin.cons_zero]
  | succ i => rw [Fin.cons_succ]; exact q i

theorem split {W : Code (n+1)} (a : ¬Vanishes S W) :
    ∃ z ∈ S, ∃ r : Block n, On S r ∧ value (Fin.cons z r) W ≠ 0 := by
  by_contra! v
  apply a
  intro r p
  have y := v (r 0) (p 0) (Fin.tail r) (fun i => p i.succ)
  rwa [Fin.cons_self_tail] at y

theorem witness (H : Region m S) (c : Covers S I x) (a : ¬Vanishes S G) :
    ∃ t ∈ I, FastGrid.head (x t) G ∉ equationsOf S := by
  obtain ⟨z,p,r,q,b⟩ := split a
  by_contra! h
  apply b
  rw [←pin_read]
  apply c (pin z G) _ r q
  intro t j
  rw [pin_read,←head_read (H.valid _ p)]
  exact h t j _ ⟨z,p,rfl⟩

end
end Three.FastHead
