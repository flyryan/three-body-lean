module

public import ThreeBody.SpatialBatch

/-! # Running a series from numbers without a prior physical certificate -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

/-- There is no real number in the runtime representation. -/
structure Number where
  data : Name
  valid : ∃ x, Rep data x

def known (q : ℚ) : Number := ⟨lit q,q,literal q⟩

def Number.plus (p q : Number) : Number where
  data := add p.data q.data
  valid := by
    obtain ⟨x,hx⟩ := p.valid
    obtain ⟨y,hy⟩ := q.valid
    exact ⟨x+y,hx.add hy⟩

def Number.minus (p q : Number) : Number where
  data := sub p.data q.data
  valid := by
    obtain ⟨x,hx⟩ := p.valid
    obtain ⟨y,hy⟩ := q.valid
    exact ⟨x-y,hx.sub hy⟩

def Number.times (p q : Number) : Number where
  data := mul p.data q.data
  valid := by
    obtain ⟨x,hx⟩ := p.valid
    obtain ⟨y,hy⟩ := q.valid
    exact ⟨x*y,hx.mul hy⟩

def numbers : Ops Number := ⟨known,Number.plus,Number.minus,Number.times⟩

theorem Number.readable (p : Number) : Readable p.data := by
  obtain ⟨_,h⟩ := p.valid
  exact h.readable

theorem forget : Morphism numbers streams Number.data :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

structure Initial where
  params : Params Number
  seed : Coord → Number

def Initial.input (d : Initial) : Input :=
  ⟨mapParams Number.data d.params,Number.data ∘ d.seed⟩

def fromFractions (p : Params ℚ) (v : Coord → ℚ) : Initial :=
  ⟨mapParams known p,known ∘ v⟩

lemma Initial.entry (d : Initial) (c : Circuit.Plan) (m i : ℕ) (j : Coord) :
    ∃ x, Rep (fun n => (generate c d.input m n).entry i j) x := by
  have he : (fun n => (generate c d.input m n).entry i j) =
      ((Circuit.tableWith c numbers d.params d.seed m).entry i j).data := by
    rw [Circuit.map_entryWith forget]
    funext n
    exact (Circuit.map_entryWith (specialize n) c d.input.params d.input.seed m i j).symm
  rw [he]
  exact Number.valid _

theorem Initial.available (d : Initial) (c : Circuit.Plan) : Available c d.input := by
  intro m k
  have he : ∀ᶠ n in atTop, precise (generate c d.input (m-1) n) m n k = true := by
    simp only [precise,decide_eq_true_eq,eventually_all]
    intro i j
    obtain ⟨_,h⟩ := d.entry c (m-1) i.val j
    exact h.eventually_fine k
  exact ((scale_top k).eventually he).exists

def Initial.source (d : Initial) (c : Circuit.Plan) (t : Number) : ℕ → Search.Prefix :=
  supply c d.input t.data (d.available c) t.readable

theorem Initial.source_ok {d : Initial} {M : Masses} {e δ T : ℝ} {x : Sphere} {t : Number}
    (h : Describes d.input M e δ x) (ht : Rep t.data T) (c : Circuit.Plan) :
    Search.Supply (d.source c t) (seriesTerm M e δ x) T :=
  h.supply_ok ht _ _

end ThreeBody.Space.Enclosures
