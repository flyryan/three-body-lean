import FastGridRead

/-! Paired formulas for Newtonian derivatives in independently moving state slots. -/
namespace Three.FastGrid
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data MvPolynomial
variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}


/-- A syntactic derivative witness. Only the evaluation, not the choice of
a representative for a derivative, will enter the comparison. -/
inductive Pair (m : Data) (c : Fin n → ℝ) : Code n → Code n → Prop
  | num (r : ℝ) : Pair m c (C r) 0
  | zero : Pair m c (X none) 0
  | atom (i : Fin n) (z : Symbols) :
      Pair m c (X (some (i,z))) (C (c i) * Sampled.lift i (m.derivative (symbols z)))
  | add {F G P Q : Code n} (f : Pair m c F P) (g : Pair m c G Q) : Pair m c (F+G) (P+Q)
  | mul {F G P Q : Code n} (f : Pair m c F P) (g : Pair m c G Q) : Pair m c (F*G) (P*G+F*Q)

theorem exists_pair (m : Data) (c : Fin n → ℝ) (F : Code n) : ∃ P, Pair m c F P := by
  induction F using MvPolynomial.induction_on with
  | C r => exact ⟨_,.num _⟩
  | add f g a b =>
    obtain ⟨_,i⟩ := a
    obtain ⟨_,j⟩ := b
    exact ⟨_,i.add j⟩
  | mul_X f i a =>
    obtain ⟨_,h⟩ := a
    rcases i with _|⟨k,u⟩
    · exact ⟨_,h.mul .zero⟩
    · exact ⟨_,h.mul (.atom k u)⟩

def slope (m : Data) (c : Fin n → ℝ) (f : Code n) := (exists_pair m c f).choose

theorem slopes (m : Data) (c : Fin n → ℝ) (f : Code n) : Pair m c f (slope m c f) :=
  (exists_pair m c f).choose_spec

structure Runs (m : Data) (S : Set Snapshot) (c : Fin n → ℝ) (I : Set ℝ)
    (x : ℝ → Block n) : Prop where
  stays : ∀ t ∈ I, On S (x t)
  valid : ∀ t ∈ I, ∀ i, m.Valid (x t i)
  phase : ∀ t ∈ I, ∀ i (f : Phase), HasDerivAt (fun s => observe (relative (x s i)) f)
    (c i * observe (relative (x t i)) (m.derivative f)) t

lemma nil (r : Block n) : value r (X none) = 0 := by
  rw [value,Sampled.point,eval_X]
  rfl

variable {x : ℝ → Block n}

theorem Pair.deriv (h : Pair m c F P) (u : Runs m S c I x) (k : t ∈ I) :
    HasDerivAt (fun s => value (x s) F) (value (x t) P) t := by
  induction h with
  | num r =>
    simp only [literal,map_zero]
    exact hasDerivAt_const _ _
  | zero =>
    simp only [nil,map_zero]
    exact hasDerivAt_const _ _
  | atom i z =>
    simp only [letter,map_mul,literal,block _ i (u.valid t k i)]
    exact u.phase t k i _
  | add _ _ a b =>
    simp only [map_add]
    exact a.add b
  | mul _ _ a b =>
    simp only [map_mul,map_add]
    exact a.mul b

end
end Three.FastGrid
