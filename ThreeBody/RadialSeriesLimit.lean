module

public import ThreeBody.RadialSeriesBounds

/-! # Both finite bounds converge to the same radial time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

lemma width_le (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    cap n x y - partialTime n x y ≤ x*y^n := by
  rw [width_exact]
  exact div_le_self (by positivity) (by simp)

theorem lower_limit (hx : 0 ≤ x) (hy : y ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => partialTime n x y) atTop (𝓝 (value x y)) := by
  have hh : Tendsto (fun n : ℕ => x*y^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hy.1 hy.2).const_mul x
  have hy' : y ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hy
  have h₁ : Tendsto (fun n : ℕ => value x y - x*y^n) atTop (𝓝 (value x y)) := by
    simpa using (tendsto_const_nhds (x := value x y)).sub hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds ?_
    (fun n => (enclosure hx hy' n).1)
  intro n
  linarith only [width_le hx hy.1 n,(enclosure hx hy' n).2]

theorem upper_limit (hx : 0 ≤ x) (hy : y ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => cap n x y) atTop (𝓝 (value x y)) := by
  have hh : Tendsto (fun n : ℕ => x*y^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hy.1 hy.2).const_mul x
  have hy' : y ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hy
  have h₁ : Tendsto (fun n : ℕ => value x y + x*y^n) atTop (𝓝 (value x y)) := by
    simpa using (tendsto_const_nhds (x := value x y)).add hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁
    (fun n => (enclosure hx hy' n).2) ?_
  intro n
  linarith only [width_le hx hy.1 n,(enclosure hx hy' n).1]

theorem value_zero (hx : 0 ≤ x) : value x 0 = 2*x/3 := by
  have hh := enclosure hx (by norm_num : (0:ℝ) ∈ Icc 0 1) 1
  simp only [cap,base,tailSize,pow_one,mul_zero,zero_div,add_zero,mem_Icc] at hh
  exact le_antisymm hh.2 hh.1

theorem value_strict (hx : 0 < x) (hy : y ∈ Ioo (0:ℝ) 1) :
    value x y ∈ Ioo (2*x/3) x := by
  have hy' : y ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hy
  constructor
  · refine lt_of_lt_of_le ?_ (enclosure hx.le hy' 2).1
    rw [partial_add,base]
    have := hy.1
    exact lt_add_of_pos_right _ (by positivity)
  refine lt_of_le_of_lt (enclosure hx.le hy' 1).2 ?_
  rw [cap,base,tailSize]
  norm_num
  nlinarith [hy.2]

end ThreeBody.Sundman.RadialSeries
