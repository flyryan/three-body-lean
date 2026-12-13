module

public import ThreeBody.RadialSeriesAdaptive

/-! # Recognizing every time strictly below the lower endpoint -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

theorem initial_cut (he : 0 ≤ e) (hi : 0 < x) (hd : 0 < d) (hb : 2*e*x < d^2)
    {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc 0 e) (hl : Tendsto a atTop (𝓝 e)) :
    t < initialTime e x d ↔ ∃ n, t < initialLower n (a n) x d := by
  let b := fun n => 2*a n*x/d^2
  have hu : ∀ n, b n ∈ Icc 0 (2*e*x/d^2) := by
    intro n
    have hn := (ha n).1
    have hm := (ha n).2
    unfold b
    exact ⟨by positivity,by gcongr⟩
  have hs : Tendsto b atTop (𝓝 (2*e*x/d^2)) :=
    ((hl.const_mul 2).mul_const x).div_const _
  exact lower_cut (by positivity : 0 ≤ x/d) (coeff_range he hi hd hb) hu hs

end ThreeBody.Sundman.RadialSeries
