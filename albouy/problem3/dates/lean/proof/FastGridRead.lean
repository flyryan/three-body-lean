import FastAnalyticFinal
import FastTermsFinal

/-! Independent state slots. Setting the extra time symbol to zero preserves the ambient polynomial type. -/
namespace Three.FastGrid
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data MvPolynomial


abbrev Code := Sampled.Poly
abbrev Block (n : ℕ) := Fin n → Snapshot

variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}

def On (S : Set Snapshot) (r : Block n) := ∀ i, r i ∈ S
def value (r : Block n) : Code n →+* ℝ := Sampled.point 0 r
def blank (n : ℕ) : Code n →+* Code n :=
  eval₂Hom C fun j : Sampled.Var n => j.elim 0 (fun i => X (some i))

lemma letter (r : Block n) (i : Fin n) (z : Symbols) :
    value r (X (some (i,z))) = observe (relative (r i)) (symbols z) := by
  rw [value,Sampled.point,eval_X]
  rfl

lemma literal (r : Block n) (a : ℝ) : value r (C a) = a := eval_C a

lemma block (r : Block n) (i : Fin n) (k : m.Valid (r i)) (g : Phase) :
    value r (Sampled.lift i g) = observe (relative (r i)) g :=
  Sampled.read i r k g

lemma erase (t : ℝ) (r : Block n) : (Sampled.point t r).comp (blank n) = value r := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,blank,eval₂Hom_C,literal,Sampled.point,eval_C]
  rintro (_|⟨i,z⟩)
  · rw [RingHom.comp_apply,blank,eval₂Hom_X']
    change Sampled.point t r 0 = _
    rw [map_zero,value,Sampled.point,eval_X]
    rfl
  · rw [RingHom.comp_apply,blank,eval₂Hom_X',letter]
    simp only [Option.elim_some,Sampled.point,eval_X]
    rfl

lemma erase_at (t : ℝ) (r : Block n) (f : Code n) :
    Sampled.point t r (blank n f) = value r f :=
  DFunLike.congr_fun (erase t r) f

def Vanishes (S : Set Snapshot) (f : Code n) :=
  ∀ r, On S r → value r f = 0

end
end Three.FastGrid
