import FastOriginFibre

/-! The polynomial can contain both the first date and the common increment. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

open MvPolynomial

abbrev Form (m : ℕ) := MvPolynomial (Option (Sampled.Var m)) ℝ

def point (s t : ℝ) (r : Block n) : Form n →+* ℝ :=
  eval (fun i : Option (Sampled.Var n) => i.elim s (Sampled.mark t r))

def hold (s : ℝ) (z : Snapshot) : Form (n+1) →+* Code n :=
  eval₂Hom C (fun i => i.elim (C s) fun j => j.elim (X none) fun k =>
    Fin.cases (C (observe (relative z) (symbols k.2))) (fun l => X (some (l,k.2))) k.1)

def free (t : ℝ) (y : Block n) : Form (n+1) →+* PoleTime.Law :=
  eval₂Hom C (fun i => i.elim (X none) fun j => j.elim (C t) fun k =>
    Fin.cases (X (some (0,k.2))) (fun l => C (observe (relative (y l)) (symbols k.2))) k.1)

theorem hold_read (s : ℝ) (z : Snapshot) (t : ℝ) (y : Block n) (P : Form (n+1)) :
    point s t (Fin.cons z y) P = Sampled.point t y (hold s z P) := by
  have g : point s t (Fin.cons z y) = (Sampled.point t y).comp (hold s z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [point,eval_C,RingHom.comp_apply,hold,eval₂Hom_C,Sampled.point,eval_C]
    rintro (_|(_|⟨i,k⟩))
    · simp [point,hold,Sampled.point]
    · simp [point,hold,Sampled.point,Sampled.mark]
    cases i using Fin.cases with
    | zero => simp [point,hold,Sampled.point,Sampled.mark]
    | succ i => simp [point,hold,Sampled.point,Sampled.mark]
  exact DFunLike.congr_fun g P

theorem free_read (s : ℝ) (z : Snapshot) (t : ℝ) (y : Block n) (P : Form (n+1)) :
    point s t (Fin.cons z y) P = PoleTime.atTime s z (free t y P) := by
  have g : point s t (Fin.cons z y) = (PoleTime.atTime s z).comp (free t y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [point,eval_C,RingHom.comp_apply,free,eval₂Hom_C,PoleTime.atTime,Sampled.point,eval_C]
    rintro (_|(_|⟨i,k⟩))
    · simp [point,free,PoleTime.atTime,Sampled.point,Sampled.mark]
    · simp [point,free,PoleTime.atTime,Sampled.point,Sampled.mark]
    cases i using Fin.cases with
    | zero => simp [point,free,PoleTime.atTime,Sampled.point,Sampled.mark]
    | succ i => simp [point,free,PoleTime.atTime,Sampled.point,Sampled.mark]
  exact DFunLike.congr_fun g P

end
end Three.FastOrigin
