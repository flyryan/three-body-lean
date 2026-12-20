import FastGridPair

/-! Polynomial substitution at either end of the list of observation slots. -/
namespace Three.FastGrid
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data MvPolynomial
variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}


def pin (z : Snapshot) : Code (n+1) →+* Code n := eval₂Hom C
  (fun i => i.elim 0 fun j => Fin.cases
    (C (observe (relative z) (symbols j.2))) (fun k => X (some (k,j.2))) j.1)

def head (y : Block n) : Code (n+1) →+* Phase := eval₂Hom sc
  (fun i => i.elim 0 fun j => Fin.cases (symbols j.2)
    (fun k => sc (observe (relative (y k)) (symbols j.2))) j.1)

theorem pin_read (z : Snapshot) (y : Block n) (F : Code (n+1)) :
    value y (pin z F) = value (Fin.cons z y) F := by
  have r : (value y).comp (pin z) = value (Fin.cons z y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,pin,eval₂Hom_C,literal,literal]
    rintro (_|⟨i,k⟩)
    · rw [RingHom.comp_apply,pin,eval₂Hom_X',nil]
      exact map_zero _
    cases i using Fin.cases with
    | zero =>
      rw [RingHom.comp_apply,pin,eval₂Hom_X',letter,Fin.cons_zero]
      exact literal _ _
    | succ i =>
      rw [RingHom.comp_apply,pin,eval₂Hom_X',letter,Fin.cons_succ]
      exact letter _ _ _
  exact DFunLike.congr_fun r F

theorem head_read {z : Snapshot} (a : m.Valid z) (y : Block n) (F : Code (n+1)) :
    observe (relative z) (head y F) = value (Fin.cons z y) F := by
  have r : (observe (relative z)).comp (head y) = value (Fin.cons z y) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply,head,eval₂Hom_C,read_scalar a,literal]
    rintro (_|⟨i,k⟩)
    · rw [RingHom.comp_apply,head,eval₂Hom_X',nil]
      exact map_zero _
    cases i using Fin.cases with
    | zero =>
      rw [RingHom.comp_apply,head,eval₂Hom_X',letter,Fin.cons_zero]
      rfl
    | succ i =>
      rw [RingHom.comp_apply,head,eval₂Hom_X',letter,Fin.cons_succ]
      exact read_scalar a _
  exact DFunLike.congr_fun r F

end
end Three.FastGrid
