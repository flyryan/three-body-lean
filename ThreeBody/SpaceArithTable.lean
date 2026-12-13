module

public import ThreeBody.SpaceArithMapJets

/-! # Materialized coefficient tables and finite series evaluation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

/-- A value, rather than a partially applied function. Bind it once and
reuse it for every sample of the same prefix at the same precision. -/
structure Table (α : Type) where
  start : Row α
  values : Array (Row α)

variable {α β : Type} {A : Ops α} {B : Ops β} {f : α → β}

@[noinline] def tabulate (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ) : Table α :=
  let a := input v
  ⟨a,rows A P a n⟩

def Table.row (t : Table α) (k : ℕ) : Row α := t.values.getD k t.start

def Table.entry (t : Table α) (k : ℕ) : Coord → α := output (t.row k)

/-- Evaluate terms 0 through n inclusive. -/
def Table.evaluate (t : Table α) (A : Ops α) (z : α) (n : ℕ) : Row α :=
  horner A t.row z n 0

theorem tabulate_length (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ) :
    (tabulate A P v n).values.size = n+1 :=
  rows_size A P (input v) n

theorem tabulate_entry (A : Ops α) (P : Params α) (v : Coord → α) (n k : ℕ) (i : Coord) :
    (tabulate A P v n).entry k i = jets A P v n k i := rfl

theorem Morphism.entry (H : Morphism A B f) (P : Params α) (v : Coord → α) (n k : ℕ) (i : Coord) :
    f ((tabulate A P v n).entry k i) = (tabulate B (mapParams f P) (f ∘ v) n).entry k i :=
  H.jets P v n k i

theorem Morphism.evaluate (H : Morphism A B f) (P : Params α) (v : Coord → α)
    (z : α) (n m : ℕ) :
    mapRow f ((tabulate A P v n).evaluate A z m) =
      (tabulate B (mapParams f P) (f ∘ v) n).evaluate B (f z) m := by
  have he : mapRow f ∘ (tabulate A P v n).row =
      (tabulate B (mapParams f P) (f ∘ v) n).row := by
    funext k
    exact H.row_get P (input v) n k
  rw [Table.evaluate,H.horner,he]
  rfl

variable {Rel : α → ℝ → Prop} {P : Params α} {M : Masses} {e δ : ℝ}
  {x : Sphere} {v : Coord → α}

theorem tabulate_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    (hv : Tracks Rel v x) {n k : ℕ} (hk : k ≤ n) :
    Tracks Rel ((tabulate A P v n).entry k) (seriesTerm M e δ x k) :=
  jets_spec H hp hv hk

theorem evaluate_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    (hv : Tracks Rel v x) {z : α} {r : ℝ} (hz : Rel z r) {m n : ℕ} (hm : m ≤ n) :
    RelRow Rel ((tabulate A P v n).evaluate A z m)
      (∑ i ∈ Finset.range (m+1), r^i • seriesTerm M e δ x i) := by
  have hu : ∀ k ≤ m, RelRow Rel ((tabulate A P v n).row k) (seriesTerm M e δ x k) :=
    fun k hk => rows_spec H hp hv.input_spec n k (hk.trans hm)
  simpa only [Table.evaluate,zero_add] using horner_spec H (p := (tabulate A P v n).row)
    (u := seriesTerm M e δ x) hz m 0 (by simpa only [zero_add] using hu)

end Arithmetic

end ThreeBody.Space
