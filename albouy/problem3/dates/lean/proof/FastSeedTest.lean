import FastSeedHit

/-! One nonzero derivative test on the launch suffices for each finite degree. -/
namespace Three.FastSeed
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}

theorem derivative (H : Region m S) (u : m.Persists S) (j : Room S)
    (y : Generic m S (shift b)) {W : Code (n+1)} (w : ¬Vanishes S W) :
    ∃ g : Phase, g ∉ equationsOf S ∧ ∀ z ∈ S, observe (relative z) g ≠ 0 →
      ¬Sampled.holds m b (blank (n+1) W) z := by
  obtain ⟨z,k,l⟩ := hit H u j y w
  rw [Sampled.holds_iff (H.valid z k)] at l
  push Not at l
  obtain ⟨i,p⟩ := l
  refine ⟨_,fun r => p (r _ ⟨z,k,rfl⟩),?_⟩
  intro a v e d
  exact e ((Sampled.holds_iff (H.valid a v)).mp d i)

def Test (m : Data) (S : Set Snapshot) (c : Fin n → ℝ) (k : ℕ) (g : Phase) :=
  ∀ z ∈ S, observe (relative z) g ≠ 0 → ∀ ⦃I : Set ℝ⦄ ⦃p v : ℝ → Triple⦄ ⦃s : ℝ⦄,
    m.CartesianMotion I p v → s ∈ I → (p s,v s) = z →
      ∃ F, FastPivot.Controls m S c k F ∧
        ∃ t ∈ Sampled.times I s c, value (Sampled.readings p v s c t) F ≠ 0

theorem test (H : Region m S) (u : m.Persists S) (j : Room S)
    (y : Generic m S (shift b)) (d : FastHead.Rigid m S b) (k : ℕ) :
    ∃ g : Phase, g ∉ equationsOf S ∧ Test m S b k g := by
  obtain ⟨W,v,f⟩ := FastPivot.degree H d k
  obtain ⟨g,w,e⟩ := derivative H u j y v
  refine ⟨g,w,?_⟩
  intro z i l I p V s o t a
  refine ⟨W,f,?_⟩
  by_contra! q
  apply e z i l
  rw [←a,Sampled.criterion o t]
  intro r k
  rw [Sampled.watch,erase_at]
  exact q r k

end
end Three.FastSeed
