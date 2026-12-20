import SampledFinal

/-! Freeze the first observation and shorten the list by one. -/
namespace Three.Clocks
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}

def input (y : Snapshot) : Var (n+1) → Sampled.Poly n
  | none => X none
  | some (i,j) => Fin.cases (C (observe (relative y) (symbols j)))
      (fun k => X (some (k,j))) i

def cut (y : Snapshot) : Sampled.Poly (n+1) →+* Sampled.Poly n :=
  eval₂Hom C (input y)

theorem shorten (y : Snapshot) (z : Fin n → Snapshot) (t : ℝ) :
    (point t z).comp (cut y) = point t (Fin.cons y z) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, cut, eval₂Hom_C, point, eval_C, point, eval_C]
  rintro (_|⟨i,j⟩)
  · rw [RingHom.comp_apply, cut, eval₂Hom_X', input, point, eval_X, point, eval_X]
    rfl
  rw [RingHom.comp_apply, cut, eval₂Hom_X', point, point, eval_X]
  cases i using Fin.cases with
  | zero => simp [input, mark]
  | succ k => simp [input, mark]

def others (t : ℝ) (z : Fin n → Snapshot) : Var (n+1) → Phase
  | none => sc t
  | some (i,j) => Fin.cases (symbols j)
      (fun k => sc (observe (relative (z k)) (symbols j))) i

def hold (t : ℝ) (z : Fin n → Snapshot) : Sampled.Poly (n+1) →+* Phase :=
  eval₂Hom sc (others t z)

end
end Three.Clocks
