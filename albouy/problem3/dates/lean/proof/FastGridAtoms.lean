import FastGridSpan

/-! Separating the first slot from the shorter observation curve for each symbol. -/
namespace Three.FastGrid
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data MvPolynomial
variable {m : Data} {n : ℕ} {b : Fin (n+1) → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {x : ℝ → Block n} {F G P Q : Code (n+1)} {l r d : ℝ}
open FastTerms


def Splits (m : Data) (S : Set Snapshot) (I : Set ℝ) (x : ℝ → Block n)
    (a : ℝ) (F P : Code (n+1)) :=
  ∃ f p, SumOf m a I (span x) f p ∧ ∀ z ∈ S, ∀ t ∈ I,
    f (relative z) t = value (Fin.cons z (x t)) F ∧
    p (relative z) t = value (Fin.cons z (x t)) P

lemma number {a y : ℝ}
    (u : ∀ z ∈ S, ∀ t ∈ I, value (Fin.cons z (x t)) F = y) :
    Splits m S I x a F 0 := by
  refine ⟨_,_,.atom 1 (mem_const x y) (u:=fun _ => 0) (fun t _ => hasDerivAt_const t y),?_⟩
  intro z j t k
  simp only [u z j t k,FastTerms.term,rate,m.law.one,map_one,map_zero,mul_zero,zero_mul,
    one_mul,add_zero,and_self]

lemma variable_row (q : ∀ z ∈ S, m.Valid z) (u : Runs m S (Fin.tail b) I x)
    (i : Fin (n+1)) (y : Symbols) :
    Splits m S I x (b 0) (X (some (i,y))) (C (b i) * Sampled.lift i (m.derivative (symbols y))) := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨_,_,.atom (symbols y) (mem_const x 1) (u:=fun _ => 0)
      (fun t _ => hasDerivAt_const t 1),?_⟩
    intro z j t _
    have h : m.Valid ((Fin.cons z (x t) : Block (n+1)) 0) := by simpa using q z j
    simp only [FastTerms.term,rate,letter,map_mul,literal,block _ _ h,Fin.cons_zero,
      mul_one,mul_zero,add_zero,and_self]
  | succ i =>
    let v := series x (X (some (i,y)))
    let w := fun t => b i.succ * observe (relative (x t i)) (m.derivative (symbols y))
    have t' (t) (k : t ∈ I) : HasDerivAt v (w t) t := by
      have r : v = fun t => observe (relative (x t i)) (symbols y) :=
        funext (fun t => letter (x t) i y)
      rw [r]
      exact u.phase t k i (symbols y)
    refine ⟨_,_,.atom 1 (mem x _) t',?_⟩
    intro z _ t k
    have h : m.Valid ((Fin.cons z (x t) : Block (n+1)) i.succ) := by
      simpa using u.valid t k i
    simp only [FastTerms.term,rate,letter,map_mul,literal,block _ _ h,Fin.cons_succ,
      w,series,m.law.one,map_one,map_zero,mul_zero,zero_mul,one_mul,zero_add,and_self]

end
end Three.FastGrid
