module

public import ThreeBody.RadialSeriesTerms

/-! # Nested finite lower and upper bounds for the comparison time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

lemma partial_add (x y : ℝ) (n : ℕ) :
    partialTime (n+1) x y = partialTime n x y + x*y^n*2/((2*n+1)*(2*n+3)) := rfl

theorem partial_mono (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Monotone (fun n => partialTime n x y) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [partial_add]
  exact le_add_of_nonneg_right (by positivity)

theorem partial_le (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    partialTime n x y ≤ cap n x y :=
  le_add_of_nonneg_right (by unfold tailSize; positivity)

theorem cap_sub (n : ℕ) (x y : ℝ) :
    cap n x y - cap (n+1) x y = x*y^n*(1-y)/(2*n+3) := by
  simp only [cap,tailSize,partial_add,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

theorem cap_anti (hx : 0 ≤ x) (hy : y ∈ Icc (0:ℝ) 1) :
    Antitone (fun n => cap n x y) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [←sub_nonneg,cap_sub]
  exact div_nonneg (mul_nonneg (mul_nonneg hx (pow_nonneg hy.1 _))
    (sub_nonneg.mpr hy.2)) (by positivity)

theorem nested (hx : 0 ≤ x) (hy : y ∈ Icc (0:ℝ) 1) (m n : ℕ) :
    partialTime m x y ≤ cap n x y :=
  (partial_mono hx hy.1 (le_max_left m n)).trans
    ((partial_le hx hy.1 _).trans (cap_anti hx hy (le_max_right m n)))

def value (x y : ℝ) := sSup (range (fun n => partialTime n x y))

theorem enclosure (hx : 0 ≤ x) (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) :
    value x y ∈ Icc (partialTime n x y) (cap n x y) := by
  have hub (m : ℕ) : partialTime m x y ≤ cap n x y := nested hx hy m n
  constructor
  · exact le_csSup ⟨cap n x y,forall_mem_range.mpr hub⟩ (⟨n,rfl⟩)
  exact csSup_le (range_nonempty _) (forall_mem_range.mpr hub)

theorem width_exact (x y : ℝ) (n : ℕ) :
    cap n x y - partialTime n x y = x*y^n/(2*n+1) := add_sub_cancel_left _ _

end ThreeBody.Sundman.RadialSeries
