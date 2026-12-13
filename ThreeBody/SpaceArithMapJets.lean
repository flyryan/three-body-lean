module

public import ThreeBody.SpaceArithMapNodes

/-! # Evaluate a whole table at a single precision before reading entries -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

lemma mapped_getD (f : α → β) (t : Array α) (k : ℕ) (a : α) :
    f (t.getD k a) = (t.map f).getD k (f a) := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map,Option.getD_map]

/-- Mapping the completed table of streams is equivalent to running the
entire algorithm once on the projected scalars. -/
theorem Morphism.rows (H : Morphism A B f) (P : Params α) (a : Row α) (n : ℕ) :
    (Arithmetic.rows A P a n).map (mapRow f) = Arithmetic.rows B (mapParams f P) (mapRow f a) n := by
  induction n with
  | zero => simp [Arithmetic.rows]
  | succ n ih =>
    rw [rows_succ,Array.map_push,H.nextRow,rows_succ,ih]
    have he : mapRow f ∘ (fun k => (Arithmetic.rows A P a n).getD k a) =
        (fun k => (Arithmetic.rows B (mapParams f P) (mapRow f a) n).getD k (mapRow f a)) := by
      funext k
      rw [Function.comp_apply,mapped_getD (mapRow f),ih]
    rw [he]

theorem Morphism.row_get (H : Morphism A B f) (P : Params α) (a : Row α) (n k : ℕ) :
    mapRow f ((Arithmetic.rows A P a n).getD k a) =
      (Arithmetic.rows B (mapParams f P) (mapRow f a) n).getD k (mapRow f a) := by
  rw [mapped_getD (mapRow f),H.rows]

/-- This equality holds at every index, including the fallback at k > n. -/
theorem Morphism.jets (H : Morphism A B f) (P : Params α) (v : Coord → α) (n k : ℕ) (i : Coord) :
    f (jets A P v n k i) = jets B (mapParams f P) (f ∘ v) n k i := by
  simp only [Arithmetic.jets,map_output f,H.row_get,map_input f]

theorem Morphism.coefficient (H : Morphism A B f) (P : Params α) (v : Coord → α)
    (k : ℕ) (i : Coord) :
    f (coefficient A P v k i) = coefficient B (mapParams f P) (f ∘ v) k i :=
  H.jets P v k k i

end Arithmetic

end ThreeBody.Space
