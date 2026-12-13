module

public import ThreeBody.SpaceArithMapField
public import ThreeBody.SpaceArithJets

/-! # Commutation through Horner evaluation, finite sums and interpolation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

lemma Morphism.zeroRow (H : Morphism A B f) : mapRow f A.zeroRow = B.zeroRow := by
  rw [Ops.zeroRow,map_input f,Ops.zeroRow]
  simp only [Function.comp_def,H.literal]

theorem Morphism.horner (H : Morphism A B f) (p : ℕ → Row α) (z : α) (n i : ℕ) :
    mapRow f (horner A p z n i) = horner B (mapRow f ∘ p) (f z) n i := by
  induction n generalizing i with
  | zero => simp only [Arithmetic.horner,Function.comp_apply]
  | succ n ih =>
    rw [Arithmetic.horner,H.addRow,H.scaleRow,ih,Arithmetic.horner]
    rfl

lemma Morphism.atNode (H : Morphism A B f) (p : ℕ → Row α) (n j : ℕ) :
    mapRow f (atNode A p n j) = atNode B (mapRow f ∘ p) n j := by
  rw [Arithmetic.atNode,H.horner,H.literal]
  rfl

lemma Morphism.sumRows (H : Morphism A B f) (p : ℕ → Row α) (n : ℕ) :
    mapRow f (sumRows A p n) = sumRows B (mapRow f ∘ p) n := by
  induction n with
  | zero => simpa [Arithmetic.sumRows] using H.zeroRow
  | succ n ih =>
    rw [Arithmetic.sumRows,Nat.fold_succ,H.addRow,Arithmetic.sumRows,Nat.fold_succ]
    exact congrArg (fun a => B.addRow a (mapRow f (p n))) ih

theorem Morphism.extract (H : Morphism A B f) (P : Params α) (p : ℕ → Row α) (n : ℕ) :
    mapRow f (extract A P p n) = extract B (mapParams f P) (mapRow f ∘ p) n := by
  rw [Arithmetic.extract,H.sumRows,Arithmetic.extract]
  simp only [Function.comp_def,H.scaleRow,H.literal,H.vectorField,H.atNode]

theorem Morphism.nextRow (H : Morphism A B f) (P : Params α) (p : ℕ → Row α) (n : ℕ) :
    mapRow f (nextRow A P p n) = nextRow B (mapParams f P) (mapRow f ∘ p) n := by
  simp only [Arithmetic.nextRow,H.scaleRow,H.addRow,H.extract,H.literal,Function.comp_apply]
  rfl

end Arithmetic

end ThreeBody.Space
