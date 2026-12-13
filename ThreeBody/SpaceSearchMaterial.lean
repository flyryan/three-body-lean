module

public import ThreeBody.SpaceSearchSeek
public import ThreeBody.SpaceArithTable

/-! # Turning a materialized arithmetic table into finite search input -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

open Arithmetic

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {M : Masses} {m : Weights} {p : Packet} {n k j d : ℕ}
  {s : ℕ → Prefix} {u : Prefix}

variable {α : Type}

/-- The row values have already been reduced to rationals when their
coordinate accessors are made. -/
@[noinline] def Prefix.ofRows (t : ℚ) (r : Array (Row ℚ)) : Prefix :=
  ⟨t,r.map output⟩

/-- Reduce each of the 26 scalars in each row exactly once, before probes. -/
@[noinline] def Prefix.fromTable (t : ℚ) (r : Table α) (g : α → ℚ) : Prefix :=
  Prefix.ofRows t (r.values.map (mapRow g))

lemma Prefix.fromTable_size (t : ℚ) (r : Table α) (g : α → ℚ) :
    (Prefix.fromTable t r g).table.size = r.values.size := by
  simp only [Prefix.fromTable,Prefix.ofRows,Array.size_map]

lemma Prefix.fromTable_value (t : ℚ) (r : Table α) (g : α → ℚ) {j : ℕ}
    (hj : j < r.values.size) (i : Coord) :
    (Prefix.fromTable t r g).atRow j i = g (r.entry j i) := by
  rw [Table.entry,map_output g]
  simp [Prefix.atRow,Prefix.fromTable,Prefix.ofRows,Table.row,Array.getD_eq_getD_getElem?,hj]

theorem Prefix.fromTable_good {t : ℚ} {r : Table α} {g : α → ℚ}
    (hn : n ≤ r.values.size) (ht : |T - (t:ℝ)| ≤ (noise k:ℝ))
    (hr : ∀ j < n, ∀ i, |sample (a j) i - (g (r.entry j i):ℝ)| ≤ (noise k:ℝ)) :
    (Prefix.fromTable t r g).Good a T n k where
  size := by rw [Prefix.fromTable_size]; exact hn
  time := ht
  coeff := by
    intro j hj i
    rw [Prefix.fromTable_value _ _ _ (hj.trans_le hn)]
    exact hr j hj i

end Search

end ThreeBody.Space
