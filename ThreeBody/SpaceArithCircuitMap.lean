module

public import ThreeBody.SpaceArithCircuitFusion

/-! # Commutation of table generation, coefficient reads and finite evaluation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

theorem map_tableWith (H : Morphism A B f) (c : Plan) (P : Params α)
    (v : Coord → α) (n : ℕ) :
    (tableWith c A P v n).values.map (mapRow f) =
      (tableWith c B (mapParams f P) (f ∘ v) n).values :=
  congrArg Stage.state (map_iterate H c P (input v) n)

theorem map_rowWith (H : Morphism A B f) (c : Plan) (P : Params α)
    (v : Coord → α) (n k : ℕ) :
    mapRow f ((tableWith c A P v n).row k) =
      (tableWith c B (mapParams f P) (f ∘ v) n).row k := by
  rw [Table.row,mapped_getD (mapRow f),map_tableWith H]
  rfl

theorem map_entryWith (H : Morphism A B f) (c : Plan) (P : Params α)
    (v : Coord → α) (n k : ℕ) (i : Coord) :
    f ((tableWith c A P v n).entry k i) =
      (tableWith c B (mapParams f P) (f ∘ v) n).entry k i := by
  rw [Table.entry,map_output f,map_rowWith H]
  rfl

theorem map_entry (H : Morphism A B f) (P : Params α) (v : Coord → α)
    (n k : ℕ) (i : Coord) :
    f ((table A P v n).entry k i) =
      (table B (mapParams f P) (f ∘ v) n).entry k i :=
  map_entryWith H plan P v n k i

theorem map_evaluateWith (H : Morphism A B f) (c : Plan) (P : Params α)
    (v : Coord → α) (z : α) (n m : ℕ) :
    mapRow f ((tableWith c A P v n).evaluate A z m) =
      (tableWith c B (mapParams f P) (f ∘ v) n).evaluate B (f z) m := by
  have he : mapRow f ∘ (tableWith c A P v n).row =
      (tableWith c B (mapParams f P) (f ∘ v) n).row :=
    funext (map_rowWith H c P v n)
  rw [Table.evaluate,H.horner,he]
  rfl

theorem map_evaluate (H : Morphism A B f) (P : Params α) (v : Coord → α)
    (z : α) (n m : ℕ) :
    mapRow f ((table A P v n).evaluate A z m) =
      (table B (mapParams f P) (f ∘ v) n).evaluate B (f z) m :=
  map_evaluateWith H plan P v z n m

end Circuit

end Arithmetic

end ThreeBody.Space
