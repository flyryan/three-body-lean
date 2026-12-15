module

public import ThreeBody.SpatialTubeLength

/-! # Scaling the pass number with the velocity tolerance -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
/-- The last index before the scaled coordinate passes a. -/
def cut (a h : ℝ) := ⌊a/h⌋₊

lemma order_cut (ha : a ≤ b) (hh : 0 < t) : cut a t ≤ cut b t :=
  Nat.floor_mono (div_le_div_of_nonneg_right ha hh.le)

lemma cut_top (ha : 0 < a) : Tendsto (cut a) (𝓝[>] 0) atTop := by
  have ht := tendsto_inv_nhdsGT_zero (𝕜:=ℝ)
  have h : Tendsto (fun t => a/t) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact ht.const_mul_atTop ha
  exact tendsto_nat_floor_atTop.comp h

lemma cut_below (ha : 0 < a) (ht : 0 < t) :
    t*(cut a t:ℝ) ≤ a := by
  rw [mul_comm]
  exact (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg ha.le ht.le))

lemma cut_above (a : ℝ) (ht : 0 < t) :
    a < t*((cut a t:ℝ)+1) := by
  rw [mul_comm]
  exact (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)

lemma cut_limit (ha : 0 < a) :
    Tendsto (fun h : ℝ => h*((cut a h:ℝ)+1)) (𝓝[>] 0) (𝓝 a) := by
  have hl : Tendsto (fun h : ℝ => a+h) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add
      (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh using (cut_above a hh).le
  filter_upwards [self_mem_nhdsWithin] with h hh
  linarith only [cut_below ha (show 0 < h from hh)]

lemma left_scale {n : ℕ} (ha : 0 < a) (ht : 0 < t) (hn : n < cut a t) :
    t*((n:ℝ)+1) ≤ a := by
  have hi : (n:ℝ)+1 ≤ cut a t := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans (cut_below ha ht)

lemma right_scale {n : ℕ} (ht : 0 < t) (hn : cut b t ≤ n) :
    b < t*((n:ℝ)+1) := by
  exact (cut_above b ht).trans_le (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.succ_le_succ hn) ht.le)

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
