module

public import ThreeBody.SevenTable
public import ThreeBody.SpaceLocalPoly

/-! # Two measurements remove the quadratic ambiguity in the common multiplier -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
abbrev Index := Fin 14
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

/-- Slots alternate time and distance, in chronological order, beginning at zero. -/
def row (i : Index) : Fin 7 := ⟨i.val/2,by omega⟩
def pickOutput (i : Index) : Seven.Output :=
  if i.val % 2 = 0 then (Seven.data (row i)).time else (Seven.data (row i)).distance
def reading (τ d₀ : Fin 7 → ℝ) (i : Index) : ℝ :=
  if i.val % 2 = 0 then τ (row i) else d₀ (row i)

theorem covered (he : Seven.Within x τ d₀) (i : Index) :
    (pickOutput i).encloses x (reading τ d₀ i) := by
  unfold reading pickOutput
  split
  · exact (he _).1
  exact (he _).2

def coefficients (i : Index) := (pickOutput i).head :: (pickOutput i).tail
def quad (i : Index) : ℤ := ((pickOutput i).tail.drop 1).headD 0

/-- The linear combination cancels the quadratic coefficient. The
remainder is bounded as a single polynomial, retaining cancellations. -/
def combo (i j : Index) : Coeff :=
  minus (times (quad j) (coefficients i)) (times (quad i) (coefficients j))

def sign (a : ℤ) : ℤ := if 0 ≤ a then 1 else -1
def linear (p : Coeff) : ℤ := (p.drop 1).headD 0
def tailCost : Coeff → ℤ
  | [] => 0
  | _ :: l => cost l + tailCost l
def gain (p : Coeff) : ℤ :=
  |linear p| - (2*(cost (p.drop 2):ℤ) + tailCost (p.drop 2))

def budget (i j : Index) : ℤ :=
  |quad j| * (pickOutput i).radius + |quad i| * (pickOutput j).radius
def multiplier (i j : Index) : ℤ := (|quad j| + |quad i|)*Seven.base

/-- All integer tests. Allowance is for x, half the physical multiplier. -/
def Passes (i j : Index) : Prop :=
  let g := gain (combo i j)
  0 < g ∧ budget i j * 10^20 ≤ 33*g ∧ multiplier i j ≤ 37506000*g

instance (i j : Index) : Decidable (Passes i j) := by
  unfold Passes
  dsimp only
  infer_instance

set_option maxHeartbeats 2000000 in
theorem all_pairs : ∀ i j : Index, i ≠ j → Passes i j := by decide +kernel

end Ribbon.Recover

end Newton

end ThreeBody.Space
