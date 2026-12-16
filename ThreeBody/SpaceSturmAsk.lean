module

public import ThreeBody.SpaceSturmEnds

/-! # An executable Sturm–Tarski sign query at all distinct real roots. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Row

/-- Twice the number of positive signs minus twice the number of negative
signs. The second polynomial shrinks in degree at each recursive call. -/
def walk : ℕ → Row → Row → ℤ
  | 0,_,_ => 0
  | n+1,p,q =>
    if trim p=[] ∨ trim q=[] then 0
    else
      highSign p*highSign q-lowSign p*lowSign q +
      walk n q (reduce (rem (times (-1) p) q))

theorem walk_ok (n : ℕ) (p q : Row) (h : (trim q).length≤n) :
    walk n p q=difference (realize p) (realize q) := by
  induction n generalizing p q with
  | zero =>
    have he := (trim_iff q).mp (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h))
    rw [walk,he,difference_zero]
  | succ n ih =>
    rw [walk]
    split
    · rename_i he
      rcases he with hp|hq
      · rw [(trim_iff _).mp hp,difference_zero_left]
      rw [(trim_iff _).mp hq,difference_zero]
    rename_i he
    rw [not_or,trim_iff,trim_iff] at he
    have hk := degree_rem (times (-1) p) he.2
    rw [difference_step he.1 he.2,high_ok,high_ok,low_ok,low_ok,ih _ _
      (by rw [trim_reduced]; omega),reduced_ok,rem_ok _ he.2,times_ok]
    simp

/-- The exact Tarski query with a rational coefficient list.
At zero polynomial the root set convention is empty. -/
def ask (p w : Row) : ℤ :=
  let q := reduce (product (differential p) w)
  walk (trim q).length p q / 2

noncomputable def zeros (p : Row) : Finset ℝ := (realize p).roots.toFinset

theorem ask_ok (p w : Row) :
    ask p w=∑ x ∈ zeros p, (sign (eval x (realize w)) : ℤ) := by
  simp only [ask,walk_ok _ _ _ le_rfl,reduced_ok,product_ok,diff_ok,zeros]
  by_cases h : realize p=0
  · simp [h,difference_zero_left]
  rw [sturm_tarski h,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]

end Row

end ThreeBody.Space.RootSigns
