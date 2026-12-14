module

public import ThreeBody.SpaceNewtonRadixSpec
public import ThreeBody.SpaceNewtonRibbonPath

/-! # Decoding three vector paths from nine packed polynomials. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

abbrev Matrix3 (α : Type) := Bodies (Bodies α)
abbrev Set9 := Matrix3 Word
abbrev Points := Matrix3 ℤ

def cells {α β : Type} (f : α → β) : Matrix3 α → Matrix3 β := map3 (map3 f)
def ok3 {α : Type} (f : α → Bool) (a : Bodies α) : Bool := f a.1 && f a.2.1 && f a.2.2
def All3 {α : Type} (f : α → Prop) (a : Bodies α) : Prop := f a.1 ∧ f a.2.1 ∧ f a.2.2

lemma all3 {α : Type} {f : α → Bool} {P : α → Prop} (h : ∀ a, f a = true → P a)
    {z : Bodies α} (hz : ok3 f z = true) : All3 P z := by
  simp only [ok3,Bool.and_eq_true] at hz
  exact ⟨h _ hz.1.1,h _ hz.1.2,h _ hz.2⟩

theorem All3.map {α β : Type} {P : α → Prop} {Q : β → Prop} {z : Bodies α}
    (h : All3 P z) {f : α → β} (hf : ∀ a, P a → Q (f a)) : All3 Q (map3 f z) :=
  ⟨hf _ h.1,hf _ h.2.1,hf _ h.2.2⟩

theorem All3.pick {α : Type} {P : α → Prop} {z : Bodies α}
    (h : All3 P z) (i : Pair) : P (Newton.pick i z) := by
  cases i
  · exact h.1
  · exact h.2.1
  exact h.2.2

def digitsOK (B : Spec) : Set9 → Bool := ok3 (ok3 (Word.fits B))
def Clean (B : Spec) : Set9 → Prop := All3 (All3 (Word.Valid B))
def encode9 (B : Spec) := cells (Word.code B)
def slope9 (B : Spec) := cells (Word.slope B)
def start9 (B : Spec) := cells (Word.start B)
def finish9 (B : Spec) := cells (Word.finish B)
def toVec {α : Type} (f : α → ℝ) (z : Bodies α) : E :=
  WithLp.toLp 2 ![f z.1,f z.2.1,f z.2.2]
def toTriple {α : Type} (f : α → ℝ) := map3 (toVec f)
def atZ := toTriple (fun a : ℤ => (a:ℝ))
def read9 (B : Spec) (z : Set9) (t : ℝ) : Triple3 :=
  toTriple (fun w => Word.eval B w t) z
def path9 (R : ℕ) (B : Spec) (z : Set9) (t : ℝ) := (R:ℝ)⁻¹ • read9 B z t

variable {B₀ : Spec} {Z : Set9} {L : Layout}

lemma clean_of_ok (hB : B₀.Safe) (hz : digitsOK B₀ Z = true) : Clean B₀ Z :=
  all3 (fun _ h => all3 (fun _ h' => Word.valid_of_fits hB h') h) hz

lemma Clean.next (hz : Clean B₀ Z) (hB : B₀.Safe) :
    Clean B₀.trim (slope9 B₀ Z) :=
  All3.map hz (fun _ h => All3.map h fun _ h' => h'.next hB)

lemma read_one {r : Bodies Word} (hr : All3 (Word.Valid B₀) r)
    (hB : B₀.Safe) (hb : L.bits = B₀.bits) (hs : L.stride = 1) (t : ℝ) :
    Read3 L 0 t (map3 (Word.code B₀) r) (toVec (fun w => Word.eval B₀ w t) r) := by
  rw [Read3,hb,hs]
  exact ⟨hr.1.says hB t,hr.2.1.says hB t,hr.2.2.says hB t⟩

lemma Clean.read (hz : Clean B₀ Z) (hB : B₀.Safe)
    (hb : L.bits = B₀.bits) (hs : L.stride = 1) (t : ℝ) :
    Read L 0 t (encode9 B₀ Z) (read9 B₀ Z t) :=
  ⟨read_one hz.1 hB hb hs t,read_one hz.2.1 hB hb hs t,read_one hz.2.2 hB hb hs t⟩

lemma row_deriv {r : Bodies Word} (hr : All3 (Word.Valid B₀) r)
    (hB : B₀.Safe) (t : ℝ) :
    HasDerivAt (fun s => toVec (fun w => Word.eval B₀ w s) r)
      (toVec (fun w => Word.eval B₀.trim w t) (map3 (Word.slope B₀) r)) t := by
  have hh : HasDerivAt (fun s => ![r.1.eval B₀ s,r.2.1.eval B₀ s,r.2.2.eval B₀ s])
      ![(r.1.slope B₀).eval B₀.trim t,(r.2.1.slope B₀).eval B₀.trim t,
        (r.2.2.slope B₀).eval B₀.trim t] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hr.1.derivative hB t
    · exact hr.2.1.derivative hB t
    exact hr.2.2.derivative hB t
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hh

lemma Clean.deriv (hz : Clean B₀ Z) (hB : B₀.Safe) (R : ℕ) (t : ℝ) :
    HasDerivAt (path9 R B₀ Z) (path9 R B₀.trim (slope9 B₀ Z) t) t :=
  ((row_deriv hz.1 hB t).prodMk ((row_deriv hz.2.1 hB t).prodMk
    (row_deriv hz.2.2 hB t))).const_smul (R:ℝ)⁻¹

lemma initial9 (hB : B₀.Safe) (Z : Set9) : read9 B₀ Z 0 = atZ (start9 B₀ Z) := by
  simp only [read9,atZ,start9,toTriple,cells,map3,toVec,Word.first_eq hB]

lemma endRow {r : Bodies Word} (hr : All3 (Word.Valid B₀) r) (hB : B₀.Safe) :
    toVec (fun w => Word.eval B₀ w 1) r =
      toVec (fun a : ℤ => (a:ℝ)) (map3 (Word.finish B₀) r) := by
  simp only [map3,toVec,hr.1.last_eq hB,hr.2.1.last_eq hB,hr.2.2.last_eq hB]

lemma Clean.final9 (hz : Clean B₀ Z) (hB : B₀.Safe) :
    read9 B₀ Z 1 = atZ (finish9 B₀ Z) := by
  exact Prod.ext (endRow hz.1 hB) (Prod.ext (endRow hz.2.1 hB) (endRow hz.2.2 hB))

end Radix

end Newton

end ThreeBody.Space
