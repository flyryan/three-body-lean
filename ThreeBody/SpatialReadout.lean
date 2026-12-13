module

public import ThreeBody.SpatialCompute

/-! # Returning all requested rows as certified fractions -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

open Search

def exportRows (t : Table Ball) (m n : ℕ) : Array Search.Vector :=
  Array.ofFn fun i : Fin m =>
    let v := mapRow (fun a : Ball => fraction n a.mid) (t.row i.val)
    output v

theorem export_size (t : Table Ball) (m n : ℕ) : (exportRows t m n).size = m :=
  Array.size_ofFn

theorem export_value (t : Table Ball) {m n i : ℕ} (hi : i < m) (j : Coord) :
    (exportRows t m n).getD i 0 j = fraction n (t.entry i j).mid := by
  rw [Array.getD_eq_getD_getElem?,exportRows,Array.getElem?_ofFn,dite_eq_left hi]
  exact (map_output (fun a : Ball => fraction n a.mid) (t.row i) j).symm

def computed (c : Circuit.Plan) (d : Input) (h : Available c d) (m k : ℕ) :
    Array Search.Vector :=
  let n := working c d h m k
  let t := generate c d (m-1) n
  exportRows t m n

/-- At a chosen working precision the program can refuse to issue a table. -/
def attemptRows (c : Circuit.Plan) (d : Input) (m k n : ℕ) : Option (Array Search.Vector) :=
  let t := generate c d (m-1) n
  if precise t m n k then some (exportRows t m n) else none

variable {d : Input} {M : Masses} {e δ : ℝ} {x : Sphere}
  {m n k i : ℕ} {c : Circuit.Plan} {a : Array Search.Vector}

theorem Describes.exported (h : Describes d M e δ x)
    (ho : precise (generate c d (m-1) n) m n k = true) (hi : i < m) (j : Coord) :
    |sample (seriesTerm M e δ x i) j -
      ((exportRows (generate c d (m-1) n) m n).getD i 0 j:ℝ)| ≤ (noise k:ℝ) := by
  rw [export_value _ hi]
  have he := h.entry c (show i ≤ m-1 by omega) j
  exact (he.holds n).accurate (of_decide_eq_true ho ⟨i,hi⟩ j)

theorem Describes.attempt_ok (h : Describes d M e δ x)
    (ho : attemptRows c d m k n = some a) :
    a.size = m ∧ ∀ i < m, ∀ j, |sample (seriesTerm M e δ x i) j -
      (a.getD i 0 j:ℝ)| ≤ (noise k:ℝ) := by
  unfold attemptRows at ho
  dsimp only at ho
  split at ho
  next hf =>
    cases ho
    exact ⟨export_size _ _ _,fun _ hi => h.exported hf hi⟩
  contradiction

theorem Describes.computed_ok (h : Describes d M e δ x) (ha : Available c d) (m k : ℕ) :
    let a := computed c d ha m k
    a.size = m ∧ ∀ i < m, ∀ j, |sample (seriesTerm M e δ x i) j -
      (a.getD i 0 j:ℝ)| ≤ (noise k:ℝ) :=
  ⟨export_size _ _ _,fun _ hi => h.exported (working_ok c d ha m k) hi⟩

theorem Describes.eventual (h : Describes d M e δ x) (c : Circuit.Plan) (m k : ℕ) :
    ∀ᶠ n in atTop, ∃ a, attemptRows c d m k n = some a := by
  filter_upwards [h.eventually_precise c m k] with n hn
  exact ⟨_,ite_eq_left hn⟩

end ThreeBody.Space.Enclosures
