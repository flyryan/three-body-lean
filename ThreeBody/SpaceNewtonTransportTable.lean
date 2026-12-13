module

public import ThreeBody.SpaceNewtonTransportPropagate

/-! # Materialize the two signed matrix products and the diagonal rounding allowance. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

/-- Three rows of positions, three rows of velocities, and one row of
three gravitational parameters. Each row has three coordinates. -/
abbrev Axis := Fin 7 × Fin 3
abbrev Table (α : Type) := Vector (Vector α 3) 7
abbrev Square := Table (Table ℤ)

@[noinline] def tab {α : Type} (f : Axis → α) : Table α :=
  Vector.ofFn fun i => Vector.ofFn fun j => f (i,j)

def atKey {α : Type} (t : Table α) (i : Axis) : α := (t[i.1])[i.2]

lemma atKey_tab {α : Type} (f : Axis → α) : atKey (tab f) = f := by
  funext i
  simp [atKey,tab]

@[noinline] def save (f : Grid Axis) : Square := tab (fun i => tab (f i))

def read (u : Square) (i : Axis) : Axis → ℤ := atKey (atKey u i)

lemma read_save (f : Grid Axis) : read (save f) = f := by
  funext i
  rw [read,save,atKey_tab,atKey_tab]

@[noinline] def advance (K S : ℕ) (A H : Square) (d : ℕ) (r : Axis → ℚ) : Square :=
  let AH := save (product (read A) (read H))
  let e := tab (allowance S K r)
  let dd := (d:ℤ)^2
  save fun i j =>
    let c := ∑ k, read AH i k * read A j k
    c / dd + if i = j then 21 + atKey e i else 0

lemma advance_eq (K S : ℕ) (A H : Square) (d : ℕ) (r : Axis → ℚ) :
    read (advance K S A H d r) = propagate K S (read A) (read H) d r := by
  funext i j
  unfold advance
  simp only [read_save,atKey_tab,propagate,roundUp,truncate,diag,imageNum]
  have hc : Fintype.card Axis = 21 := by simp [Axis]
  rw [hc]
  split <;> simp [add_assoc]

end Transport

end Newton

end ThreeBody.Space
