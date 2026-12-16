module

public import ThreeBody.SpatialRoundingBrackets

/-! # Finding the first successful precision after any starting point -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

def scan (B : Box) : ℕ → ℕ → ℕ
  | k,0 => k
  | k,n+1 => if passes B k then k else scan B (k+1) n

variable {B : Box}
lemma range (B : Box) (k n : ℕ) : k≤scan B k n ∧ scan B k n≤k+n := by
  induction n generalizing k with
  | zero => simp [scan]
  | succ n ih =>
    have := ih (k+1)
    rw [scan]
    split <;> omega

lemma succeeds (h : separated B (2^(k+n))) : separated B (2^scan B k n) := by
  induction n generalizing k with
  | zero => simpa [scan] using h
  | succ n ih =>
    rw [scan]
    split
    · rename_i he
      exact passes_iff.mp he
    rw [show k+(n+1)=k+1+n by omega] at h
    exact ih h

lemma least (h : separated B (2^i)) (hk : k ≤ i) : scan B k n ≤ i := by
  induction n generalizing k with
  | zero => simpa [scan] using hk
  | succ n ih =>
    rw [scan]
    split
    · exact hk
    rename_i he
    have hx : k ≠ i := by rintro rfl;exact he (passes_iff.mpr h)
    exact ih (by omega)

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
