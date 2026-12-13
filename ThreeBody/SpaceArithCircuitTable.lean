module

public import ThreeBody.SpaceArithCircuitAdvance

/-! # An executable coefficient table with no interpolation at run time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

open Polynomial
variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}
  {n m i j k : ℕ}

def iterate (c : Plan) (A : Ops α) (P : Params α) (a : Row α) (n : ℕ) : Stage α :=
  n.fold (fun k _ t => advance c A P a k t) (first a)

lemma iterate_succ (c : Plan) (A : Ops α) (P : Params α) (a : Row α) (n : ℕ) :
    iterate c A P a (n+1) = advance c A P a n (iterate c A P a n) := by
  rw [iterate,Nat.fold_succ]
  rfl

lemma iterate_count (c : Plan) (A : Ops α) (P : Params α) (a : Row α) (n : ℕ) :
    (iterate c A P a n).state.size = n+1 := by
  induction n with
  | zero => simp [iterate,first]
  | succ n ih => simp only [iterate_succ,advance,Array.size_push,ih]

theorem iterate_spec (c : Plan) (H : Models A Rel) (hp : Represents Rel P M e δ)
    {a : Row α} (ha : RelRow Rel a x) (n : ℕ) :
    Matches c A Rel M e δ x a n (iterate c A P a n) := by
  induction n with
  | zero =>
    rw [iterate,Nat.fold_zero]
    exact first_spec ha
  | succ n ih =>
    rw [iterate_succ]
    exact advance_spec H hp ih

/-- Supply the plan separately to reuse one instruction list for many
initial states and precisions. The result is the ordinary Table type. -/
@[noinline] def tableWith (c : Plan) (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ) :
    Table α :=
  let a := input v
  ⟨a,(iterate c A P a n).state⟩

theorem tableWith_length (c : Plan) (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ) :
    (tableWith c A P v n).values.size = n+1 :=
  iterate_count _ _ _ _ _

theorem tableWith_spec (c : Plan) (H : Models A Rel) (hp : Represents Rel P M e δ)
    (hv : Tracks Rel v x) (hk : k ≤ n) :
    Tracks Rel ((tableWith c A P v n).entry k) (seriesTerm M e δ x k) :=
  ((iterate_spec c H hp hv.input_spec n).state k hk).output_spec

def table (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ) : Table α :=
  tableWith plan A P v n

/-- All coefficients through n are certified for the same series as the
rational interpolation recurrence. The implementation uses only primitive
arithmetic, array operations and finite folds. -/
theorem table_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    (hv : Tracks Rel v x) (hk : k ≤ n) :
    Tracks Rel ((table A P v n).entry k) (seriesTerm M e δ x k) :=
  tableWith_spec plan H hp hv hk

theorem evaluate_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    (hv : Tracks Rel v x) {z : α} {r : ℝ} (hz : Rel z r) (hm : m ≤ n) :
    RelRow Rel ((table A P v n).evaluate A z m)
      (∑ i ∈ Finset.range (m+1), r^i • seriesTerm M e δ x i) := by
  have hu : ∀ k ≤ m, RelRow Rel ((table A P v n).row k) (seriesTerm M e δ x k) :=
    fun k hk => (iterate_spec plan H hp hv.input_spec n).state k (hk.trans hm)
  simpa only [Table.evaluate,zero_add] using horner_spec H (p := (table A P v n).row)
    (u := seriesTerm M e δ x) hz m 0 (by simpa only [zero_add] using hu)

end Circuit

end Arithmetic

end ThreeBody.Space
