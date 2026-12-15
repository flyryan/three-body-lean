module

public import ThreeBody.SpaceFlyoutCoulombPotential

/-! # Asymptotic straight line in a logarithmically corrected time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
/-- Write the exterior position as `epoch M W t • W + B + o(1)`. -/
def epoch (M : Masses) (W : E) (t : ℝ) := t+shift M W*log t

def Offset (M : Masses) (f : ℝ → Triple3) (W B : E) :=
  Tendsto (fun t => jacobi M f t - epoch M W t • W) atTop (𝓝 B)

lemma shift_pos (M : Masses) (hw : 0 < ‖W‖) : 0 < shift M W :=
  div_pos (mul_pos M.grav M.total_pos) (pow_pos hw _)

lemma epoch_top (M : Masses) (W : E) : Tendsto (epoch M W) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hs : 0 ≤ shift M W := div_nonneg (mul_pos M.grav M.total_pos).le (by positivity)
  exact le_add_of_nonneg_right (mul_nonneg hs (Real.log_nonneg ht))

lemma epoch_ratio (M : Masses) (W : E) :
    Tendsto (fun t => epoch M W t/t) atTop (𝓝 1) := by
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul
    (shift M W)).const_add 1
  rw [mul_zero,add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [epoch,add_div,div_self ht.ne',mul_div_assoc,id_eq]

lemma clock_ratio (M : Masses) (W : E) :
    Tendsto (fun t => t/epoch M W t) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using (epoch_ratio M W).inv₀ one_ne_zero

lemma epoch_rate (M : Masses) (W : E) (ht : 0 < t) :
    HasDerivAt (epoch M W) (1+shift M W/t) t := by
  rw [div_eq_mul_inv]
  exact (hasDerivAt_id' t).add ((Real.hasDerivAt_log ht.ne').const_mul (shift M W))

theorem offset (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    ∃! B, Offset M f W B := by
  obtain ⟨B,hB⟩ := intercept_limit H h hx hw hW
  have hs : Offset M f W (B+shift M W • W) := by
    apply (hB.add (velocity H h hx hw hW)).congr'
    filter_upwards with t
    unfold intercept epoch
    module
  exact ⟨_,hs,fun _ hC => tendsto_nhds_unique hC hs⟩

end Tidal.LongRange

end ThreeBody.Space
