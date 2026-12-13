module

public import ThreeBody.SpaceArithNodes

/-! # Generate a shared table of the first n+1 sphere coefficients -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

/-- Append one complete row of 26 entries per recurrence step. A lookup
outside the table returns the starting row and is never needed for a
coefficient of the stated order. -/
def rows (A : Ops α) (P : Params α) (a : Row α) (n : ℕ) : Array (Row α) :=
  n.fold (fun j _ t => t.push (nextRow A P (fun k => t.getD k a) j)) #[a]

lemma rows_succ (A : Ops α) (P : Params α) (a : Row α) (n : ℕ) :
    rows A P a (n+1) = (rows A P a n).push
      (nextRow A P (fun k => (rows A P a n).getD k a) n) := by
  rw [rows,Nat.fold_succ]
  rfl

lemma rows_size (A : Ops α) (P : Params α) (a : Row α) (n : ℕ) :
    (rows A P a n).size = n+1 := by
  induction n with
  | zero => simp [rows]
  | succ n ih => rw [rows_succ,Array.size_push,ih]

theorem rows_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    {a : Row α} (ha : RelRow Rel a x) (n : ℕ) :
    ∀ k ≤ n, RelRow Rel ((rows A P a n).getD k a) (seriesTerm M e δ x k) := by
  induction n with
  | zero =>
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
    simpa [rows,Array.getD_eq_getD_getElem?,seriesTerm_zero] using ha
  | succ n ih =>
    intro k hk
    rw [rows_succ,Array.getD_eq_getD_getElem?,Array.getElem?_push,rows_size]
    rcases eq_or_ne k (n+1) with he|he
    · subst k
      simp only [ite_true,Option.getD_some]
      exact nextRow_spec (p := fun j => (rows A P a n).getD j a) (n := n) (x := x) H hp ih
    rw [ite_eq_right he,← Array.getD_eq_getD_getElem?]
    exact ih k (by omega)

/-- Calls to the returned function read the same underlying array. -/
def jets (A : Ops α) (P : Params α) (v : Coord → α) (n : ℕ) : ℕ → Coord → α :=
  let a := input v
  let t := rows A P a n
  fun k => output (t.getD k a)

theorem jets_spec (H : Models A Rel) (hp : Represents Rel P M e δ) (hv : Tracks Rel v x)
    {k n : ℕ} (hk : k ≤ n) :
    Tracks Rel (jets A P v n k) (seriesTerm M e δ x k) :=
  (rows_spec H hp hv.input_spec n k hk).output_spec

def coefficient (A : Ops α) (P : Params α) (v : Coord → α) (k : ℕ) : Coord → α :=
  jets A P v k k

theorem coefficient_spec (H : Models A Rel) (hp : Represents Rel P M e δ) (hv : Tracks Rel v x)
    (k : ℕ) :
    Tracks Rel (coefficient A P v k) (seriesTerm M e δ x k) :=
  jets_spec H hp hv le_rfl

end Arithmetic

end ThreeBody.Space
