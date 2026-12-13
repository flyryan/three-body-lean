module

public import ThreeBody.SpatialPositiveEstimate

/-! # Convergence of the energy recovered by exact sign tests -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

theorem step_limit (h : Sundman.ordinary (embed Q))
    (he : 0 ≤ p.real.energyOf (embed Q) (embed V))
    (hb : p.real.energyOf (embed Q) (embed V) ≤ (b:ℝ)) :
    Tendsto (fun n => (p.energyStep Q V b n:ℝ)) atTop
      (𝓝 (p.real.energyOf (embed Q) (embed V))) := by
  have hm : Tendsto (fun n : ℕ => (b:ℝ)/2^n) atTop (𝓝 0) := by
    simpa [one_div,inv_pow,div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (b:ℝ)
  have hh := (tendsto_const_nhds (x := p.real.energyOf (embed Q) (embed V))).sub hm
  rw [sub_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (by simpa only [min_eq_left hb] using
      (energyStep_bounds (b := b) h he n).2))
    (fun n => (energyStep_bounds (b := b) h he n).1)

theorem belowCap (h : Sundman.ordinary (embed Q))
    (hb : 2*p.real.energyOf (embed Q) (embed V)*p.real.spread (embed Q)
      < (p.real.relative (embed Q) (embed V))^2) :
    p.real.energyOf (embed Q) (embed V) < (p.energyCap Q V:ℝ) := by
  have hi := Sundman.size_pos p.real h
  rw [energyCap]
  push_cast
  rw [relative_cast,size_cast,lt_div_iff₀ (by positivity)]
  linarith only [hb]

end ThreeBody.Exact.Parameters
