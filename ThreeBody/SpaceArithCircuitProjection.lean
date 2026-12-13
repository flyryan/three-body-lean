module

public import ThreeBody.SpaceArithCircuitStep

/-! # Changing precision before computing a convolution coefficient -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

def mapHistory (f : α → β) (t : History α) : History β := t.map (Array.map f)

lemma map_history_get (f : α → β) (h : History α) (i : ℕ) :
    (h.getD i #[]).map f = (mapHistory f h).getD i #[] := by
  have he := mapped_getD (Array.map f) h i #[]
  rw [Array.map_empty] at he
  exact he

lemma map_cell (H : Morphism A B f) (h : History α) (i k : ℕ) :
    f (cell A h i k) = cell B (mapHistory f h) i k := by
  rw [cell,read,mapped_getD f,H.literal,map_history_get]
  rfl

lemma map_conv_prefix (H : Morphism A B f) (h : History α) (i j n m : ℕ) :
    f (m.fold (fun k _ acc =>
      A.add acc (A.mul (cell A h i k) (cell A h j (n-k)))) (A.literal 0)) =
    m.fold (fun k _ acc =>
      B.add acc (B.mul (cell B (mapHistory f h) i k)
        (cell B (mapHistory f h) j (n-k)))) (B.literal 0) := by
  induction m with
  | zero => simpa using H.literal 0
  | succ m ih =>
    rw [Nat.fold_succ,Nat.fold_succ,H.add,H.mul,ih,map_cell H,map_cell H]

lemma map_convolve (H : Morphism A B f) (h : History α) (i j n : ℕ) :
    f (convolve A h i j n) = convolve B (mapHistory f h) i j n :=
  map_conv_prefix H h i j n (n+1)

lemma map_parameter (f : α → β) (P : Params α) (i : Fin 8) :
    f (paramAt P i) = paramAt (mapParams f P) i := by
  fin_cases i <;> rfl

lemma map_constant (H : Morphism A B f) (n : ℕ) (x : α) :
    f (constant A n x) = constant B n (f x) := by
  unfold constant
  split
  · rfl
  exact H.literal _

lemma map_atom_step (H : Morphism A B f) (P : Params α) (v : Coord → α)
    (n : ℕ) (a : Atom) :
    f (a.step A P v n) = a.step B (mapParams f P) (f ∘ v) n := by
  cases a with
  | lit q => rw [Atom.step,map_constant H,H.literal,Atom.step]
  | param i => rw [Atom.step,map_constant H,map_parameter f,Atom.step]
  | coord i => rfl

lemma map_step (H : Morphism A B f) (P : Params α) (v : Coord → α)
    (n : ℕ) (h : History α) (a : Instruction) :
    f (a.step A P v n h) = a.step B (mapParams f P) (f ∘ v) n (mapHistory f h) := by
  cases a with
  | atom x => exact map_atom_step H P v n x
  | bin o i j =>
    cases o with
    | plus => simp only [Instruction.step,Op.step,H.add,map_cell H]
    | minus => simp only [Instruction.step,Op.step,H.sub,map_cell H]
    | times => exact map_convolve H h i j n

end Circuit

end Arithmetic

end ThreeBody.Space
