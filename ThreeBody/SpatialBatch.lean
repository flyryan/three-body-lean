module

public import ThreeBody.SpatialReadout
public import ThreeBody.SpaceSearchSeek

/-! # Keeping the first table that passes the precision test -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

open Search

/-- The bound involving Nat.find is present only in proofs. At runtime
each trial computes the table once and either keeps it or raises precision. -/
def pickRows (c : Circuit.Plan) (d : Input) (h : Available c d)
    (m k r : ℕ) (hr : r ≤ Nat.find (h m k)) :
    {a : Array Search.Vector // a = computed c d h m k} :=
  let n := scale k r
  let t := generate c d (m-1) n
  if hf : precise t m n k = true then
    ⟨exportRows t m n, by
      have he : r = Nat.find (h m k) := le_antisymm hr (Nat.find_min' (h m k) hf)
      unfold t n
      rw [he]
      rfl⟩
  else
    pickRows c d h m k (r+1) (by
      have hn : r ≠ Nat.find (h m k) := by
        intro he
        have ho := Nat.find_spec (h m k)
        rw [←he] at ho
        exact hf ho
      omega)
termination_by Nat.find (h m k) - r
decreasing_by
  have hn : r ≠ Nat.find (h m k) := by
    intro he
    have ho := Nat.find_spec (h m k)
    rw [←he] at ho
    exact hf ho
  omega

def supplyAt (c : Circuit.Plan) (d : Input) (t : Name) (h : Available c d)
    (ht : Readable t) (m k : ℕ) : Search.Prefix :=
  ⟨approx t ht k,(pickRows c d h m k 0 (Nat.zero_le _)).val⟩

def supply (c : Circuit.Plan) (d : Input) (t : Name) (h : Available c d)
    (ht : Readable t) (m : ℕ) : Search.Prefix :=
  supplyAt c d t h ht m (bits m)

variable {d : Input} {M : Masses} {e δ T : ℝ} {x : Sphere}
  {t : Name} {c : Circuit.Plan}

theorem Describes.supplyAt_ok (h : Describes d M e δ x) (ht : Rep t T)
    (ha : Available c d) (hr : Readable t) (m k : ℕ) :
    (supplyAt c d t ha hr m k).Good (seriesTerm M e δ x) T m k := by
  have he := h.computed_ok ha m k
  have hp := (pickRows c d ha m k 0 (Nat.zero_le _)).property
  rw [supplyAt,hp]
  exact ⟨he.1.ge,ht.accurate hr k,he.2⟩

theorem Describes.supply_ok (h : Describes d M e δ x) (ht : Rep t T)
    (ha : Available c d) (hr : Readable t) :
    Supply (supply c d t ha hr) (seriesTerm M e δ x) T :=
  fun m => h.supplyAt_ok ht ha hr m (bits m)

end ThreeBody.Space.Enclosures
