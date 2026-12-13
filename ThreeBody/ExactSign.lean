module

public import ThreeBody.ExactRadicals

/-! # Comparing a rational linear combination of four square roots to zero -/
@[expose] public section
namespace ThreeBody.Exact
open Real

/-- Coefficients are signed. The four radicands must be nonnegative. -/
def negative (t a b c d x y z w : ℚ) : Bool :=
  let C := (((rational.extend x).extend y).extend z).extend w
  C.neg ((((t,a),(b,0)),((c,0),(0,0))),(((d,0),(0,0)),((0,0),(0,0))))

theorem negative_iff (t a b c d : ℚ) {x y z w : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    negative t a b c d x y z w = true ↔
      (t:ℝ) + a*√x + b*√y + c*√z + d*√w < 0 := by
  have H := (((rational_correct.extend hx).extend hy).extend hz).extend hw
  unfold negative
  rw [H.neg]
  simp [value]

/-- Compare t with a linear combination, including exact equality. -/
def ordering (t a b c d x y z w : ℚ) : Ordering :=
  if negative t a b c d x y z w then .lt
  else if negative (-t) (-a) (-b) (-c) (-d) x y z w then .gt
  else .eq

theorem ordering_iff (t a b c d : ℚ) {x y z w : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    let r := (t:ℝ) + a*√x + b*√y + c*√z + d*√w
    (ordering t a b c d x y z w = .lt ↔ r < 0) ∧
    (ordering t a b c d x y z w = .eq ↔ r = 0) ∧
    (ordering t a b c d x y z w = .gt ↔ 0 < r) := by
  intro r
  have h₁ : negative t a b c d x y z w = true ↔ r < 0 :=
    negative_iff _ _ _ _ _ hx hy hz hw
  have h₂ : negative (-t) (-a) (-b) (-c) (-d) x y z w = true ↔ 0 < r := by
    rw [negative_iff _ _ _ _ _ hx hy hz hw]
    push_cast
    unfold r
    constructor <;> intro h <;> linarith only [h]
  simp only [ordering,h₁,h₂]
  rcases lt_trichotomy r 0 with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h]
  simp [h,h.ne',not_lt.mpr h.le]

end ThreeBody.Exact
