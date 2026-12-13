module

public import ThreeBody.RadialSeriesLimit

/-! # Finite continuous clocks through zero size -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

def lower (n : ℕ) (e k I : ℝ) :=
  partialTime n (scale e k √I) (fraction e k √I)

def upper (n : ℕ) (e k I : ℝ) :=
  cap n (scale e k √I) (fraction e k √I)

def radialTime (e k I : ℝ) :=
  value (scale e k √I) (fraction e k √I)

@[simp] theorem lower_zero (n : ℕ) (e k : ℝ) : lower n e k 0 = 0 := by
  unfold lower
  induction n with
  | zero => rfl
  | succ n ih => rw [partial_add,ih]; simp [scale]

@[simp] theorem upper_zero (n : ℕ) (e k : ℝ) : upper n e k 0 = 0 := by
  change lower n e k 0 + _ = _
  simp [tailSize,scale]

lemma scale_cont (he : 0 ≤ e) (hk : 0 < k) :
    Continuous (fun x : ℝ => scale e k √x) :=
  ((continuous_id.sqrt).mul continuous_id.sqrt.sqrt).div
    ((continuous_const.mul ((continuous_const.mul continuous_id.sqrt).add continuous_const)).sqrt)
    (fun x => by positivity)

lemma fraction_cont (he : 0 ≤ e) (hk : 0 < k) :
    Continuous (fun x : ℝ => fraction e k √x) :=
  (continuous_const.mul continuous_id.sqrt).div
    ((continuous_const.mul continuous_id.sqrt).add continuous_const)
    (fun x => (sum_pos he hk (sqrt_nonneg x)).ne')

theorem lower_cont (he : 0 ≤ e) (hk : 0 < k) (n : ℕ) :
    Continuous (lower n e k) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ih.add ((((scale_cont he hk).mul ((fraction_cont he hk).pow n)).mul
      continuous_const).div_const _)

theorem upper_cont (he : 0 ≤ e) (hk : 0 < k) (n : ℕ) :
    Continuous (upper n e k) :=
  (lower_cont he hk n).add (((scale_cont he hk).mul
    ((fraction_cont he hk).pow n)).div_const _)

theorem bracket (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < x) (n : ℕ) :
    radialTime e k x ∈ Icc (lower n e k x) (upper n e k x) :=
  enclosure (scale_pos he hk (sqrt_pos.mpr hi)).le
    (Ico_subset_Icc_self (fraction_range he hk (sqrt_nonneg x))) n

theorem lower_tendsto (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < x) :
    Tendsto (fun n => lower n e k x) atTop (𝓝 (radialTime e k x)) :=
  lower_limit (scale_pos he hk (sqrt_pos.mpr hi)).le (fraction_range he hk (sqrt_nonneg x))

theorem upper_tendsto (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < x) :
    Tendsto (fun n => upper n e k x) atTop (𝓝 (radialTime e k x)) :=
  upper_limit (scale_pos he hk (sqrt_pos.mpr hi)).le (fraction_range he hk (sqrt_nonneg x))

end ThreeBody.Sundman.RadialSeries
