import FastHeadDrift

/-! Hold the first state fixed and differentiate all other entries. -/
namespace Three.FastHead
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid MvPolynomial
variable {m : Data} {n : ℕ} {b : Fin (n+1) → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {x : ℝ → Block n} {F G P Q : Code (n+1)} {l r d : ℝ}
variable {z : Snapshot} {t : ℝ}

theorem tail_motion (h : Pair m b F P) (u : Runs m S (Fin.tail b) I x)
    (e : m.Valid z) (k : t ∈ I) :
    HasDerivAt (fun s => value (Fin.cons z (x s)) F)
      (value (Fin.cons z (x t)) P -
        b 0 * observe (relative z) (m.derivative (FastGrid.head (x t) F))) t := by
  have dc : ∀ r : ℝ, m.derivative (sc r) = 0 := m.Dconst
  induction h with
  | num r =>
    rw [FastGrid.head,eval₂Hom_C,dc]
    simp only [literal,map_zero,mul_zero,sub_zero]
    exact hasDerivAt_const _ _
  | zero =>
    have z0 : m.derivative 0 = 0 := by simpa using dc 0
    rw [FastGrid.head,eval₂Hom_X']
    change HasDerivAt _ (_ - _ * observe _ (m.derivative 0)) _
    simp only [nil,map_zero,z0,mul_zero,sub_zero]
    exact hasDerivAt_const _ _
  | atom i z' =>
    rw [map_mul,literal,FastGrid.head,eval₂Hom_X']
    cases i using Fin.cases with
    | zero =>
      have j : m.Valid ((Fin.cons z (x t) : Block (n+1)) (0 : Fin (n+1))) := by rwa [Fin.cons_zero]
      rw [block _ 0 j,Fin.cons_zero]
      simp only [letter, Fin.cons_zero,Option.elim_some,Fin.cases_zero,sub_self]
      exact hasDerivAt_const _ _
    | succ i =>
      have j : m.Valid ((Fin.cons z (x t) : Block (n+1)) i.succ) := by
        rw [Fin.cons_succ]
        exact u.valid t k _
      rw [block _ _ j,Fin.cons_succ]
      simp only [letter, Fin.cons_succ, Option.elim_some,Fin.cases_succ,dc,map_zero,mul_zero,sub_zero]
      exact u.phase t k i _
  | add _ _ a b' =>
    simp only [map_add,m.law.add]
    convert a.add b' using 1
    ring
  | mul _ _ a b' =>
    simp only [map_mul,map_add,prodD m.law,head_read e]
    convert a.mul b' using 1
    ring

end
end Three.FastHead
