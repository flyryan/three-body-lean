module

public import ThreeBody.SpatialPrecision
public import ThreeBody.SpaceArithCircuitMap

/-! # Finite computation of any coefficient table to any prescribed accuracy -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

structure Input where
  params : Params Name
  seed : Coord → Name

structure Describes (d : Input) (M : Masses) (e δ : ℝ) (x : Sphere) : Prop where
  params : Represents Rep d.params M e δ
  seed : Tracks Rep d.seed x

/-- A single table, through the term of degree m, at n bits after the point. -/
@[noinline] def generate (c : Circuit.Plan) (d : Input) (m n : ℕ) : Table Ball :=
  let f : Name → Ball := fun v => v n
  Circuit.tableWith c (fixed n) (mapParams f d.params) (f ∘ d.seed) m

def precise (t : Table Ball) (m n k : ℕ) : Bool :=
  decide (∀ i : Fin m, ∀ j : Coord, fine n k (t.entry i.val j) = true)

variable {d : Input} {M : Masses} {e δ : ℝ} {x : Sphere} {m i : ℕ}

theorem Describes.entry (h : Describes d M e δ x) (c : Circuit.Plan) (hi : i ≤ m)
    (j : Coord) : Rep (fun n => (generate c d m n).entry i j)
      (sample (seriesTerm M e δ x i) j) := by
  have he : (fun n => (generate c d m n).entry i j) =
      (Circuit.tableWith c streams d.params d.seed m).entry i j := by
    funext n
    exact (Circuit.map_entryWith (specialize n) c d.params d.seed m i j).symm
  rw [he]
  exact Circuit.tableWith_spec c streams_model h.params h.seed hi j

/-- All m requested rows at once, with no comparison against an unknown real. -/
theorem Describes.eventually_precise (h : Describes d M e δ x) (c : Circuit.Plan)
    (m k : ℕ) :
    ∀ᶠ n in atTop, precise (generate c d (m-1) n) m n k = true := by
  simp only [precise,decide_eq_true_eq,eventually_all]
  intro i j
  have hi : i.val ≤ m-1 := by omega
  exact (h.entry c hi j).eventually_fine k

def Available (c : Circuit.Plan) (d : Input) :=
  ∀ m k, ∃ r, precise (generate c d (m-1) (scale k r)) m (scale k r) k = true

theorem Describes.available (h : Describes d M e δ x) (c : Circuit.Plan) : Available c d :=
  fun m k => ((scale_top k).eventually (h.eventually_precise c m k)).exists

def working (c : Circuit.Plan) (d : Input) (h : Available c d) (m k : ℕ) : ℕ :=
  scale k (Nat.find (h m k))

theorem working_ok (c : Circuit.Plan) (d : Input) (h : Available c d) (m k : ℕ) :
    let n := working c d h m k
    precise (generate c d (m-1) n) m n k = true :=
  Nat.find_spec (h m k)

end ThreeBody.Space.Enclosures
