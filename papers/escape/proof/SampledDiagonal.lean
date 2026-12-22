import SampledDerivative

/-! Every derivative taken at the common starting time reads one lifted observation. -/
namespace Three.Sampled
noncomputable section
open RealPhase RealPhase.Data MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {c : Fin n → ℝ}

def diag (n : ℕ) : Poly n →+* Phase :=
  eval₂Hom sc (fun i : Var n => i.elim 0 (fun j => symbols j.2))

lemma opening {r : Snapshot} (k : m.Valid r) :
    (observe (relative r)).comp (diag n)=point (n:=n) 0 (fun _ => r) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, diag, eval₂Hom_C, read_scalar k, point, eval_C]
  rintro (_|⟨i,j⟩)
  · rw [RingHom.comp_apply, diag, eval₂Hom_X', point,eval_X]
    exact map_zero (observe (relative r))
  · rw [RingHom.comp_apply, diag, eval₂Hom_X', point,eval_X]
    rfl

def holds (m : Data) (c : Fin n → ℝ) (f : Poly n) (r : Snapshot) : Prop :=
  JetPath.flat (D m c) f (point 0 (fun _ => r))

lemma holds_iff {r : Snapshot} (k : m.Valid r) {f : Poly n} :
    holds m c f r ↔ ∀ i : ℕ, observe (relative r) (diag n ((D m c)^[i] f))=0 := by
  unfold holds JetPath.flat
  rw [←opening k]
  rfl

theorem extend {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ} (s : S ⊆ m.shell h ℓ)
    (d : Patch.family S) {f : Poly n} (a : ∀ z∈S, holds m c f z) :
    ∀ z∈m.shell h ℓ, holds m c f z := by
  intro z k
  apply (holds_iff k.1).mpr
  intro i
  exact Patch.propagate s d (fun _ j => (holds_iff (s j).1).mp (a _ j) i) z k

end
end Three.Sampled
