import JetPathFinal

/-! Independent symbols for physical time and each observation block. -/
namespace Three.Sampled
noncomputable section
open RealPhase RealPhase.Data MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {c : Fin n → ℝ}

abbrev Var (n : ℕ) := Option (Fin n × Symbols)
abbrev Poly (n : ℕ) := MvPolynomial (Var n) ℝ

def mark (t : ℝ) (r : Fin n → Snapshot) : Var n → ℝ :=
  fun x => x.elim t (fun i => observe (relative (r i.1)) (symbols i.2))

def point (t : ℝ) (r : Fin n → Snapshot) : Poly n →+* ℝ := eval (mark t r)

def block (i : Fin n) : MvPolynomial Symbols ℝ →+* Poly n :=
  eval₂Hom C (fun j => X (some (i,j)))

lemma component (i : Fin n) (r : Fin n → Snapshot) (u : m.Valid (r i)) :
    (point t r).comp (block i) = (observe (relative (r i))).comp fromSymbols := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, RingHom.comp_apply, block, eval₂Hom_C, point, eval_C]
    rw [fromSymbols, eval₂Hom_C]
    exact (read_scalar u c).symm
  · intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, block, eval₂Hom_X', point, eval_X,
      fromSymbols, eval₂Hom_X']
    rfl

def lift (i : Fin n) (f : Phase) : Poly n :=
  block i (Classical.choose (onto f))

lemma read (i : Fin n) (r : Fin n → Snapshot) (a : m.Valid (r i)) (f : Phase) :
    point t r (lift i f) = observe (relative (r i)) f := by
  unfold lift
  rw [←RingHom.comp_apply, component i r a, RingHom.comp_apply, Classical.choose_spec (onto f)]

end
end Three.Sampled
