module

public import ThreeBody.SpaceFlyoutCoulombSquare

/-! # Remainder bound for the acceleration after removing the monopole -/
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
lemma pull_error (hx : x ≠ 0) (hz : Tendsto Z atTop (𝓝 x))
    (he : Tendsto (fun v : ℝ => v • (Z v - x)) atTop (𝓝 0)) :
    Tendsto (fun v : ℝ => v • (pull (Z v) - pull x)) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := (pull_diff hx).isBigO_sub.bound
  refine squeeze_zero_norm' (a:=fun v : ℝ => b*‖v • (Z v - x)‖) ?_ ?_
  · filter_upwards [hz.eventually hb] with v hv
    rw [norm_smul,norm_smul,mul_left_comm b]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  simpa only [norm_zero,mul_zero] using he.norm.const_mul b

theorem force_error (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    Tendsto (fun v : ℝ => v • ((v^2)^2 • force M f (v^2)+shift M W • W))
      atTop (𝓝 0) := by
  have hy := RadialPhase.limiting_ray ((motion H h).mono fun _ ht => ht.1) hW
  obtain ⟨hs,ht⟩ := Average.scaled_vectors hx hy
  obtain ⟨h₁,h₂⟩ := sq_vectors H h hx hw hW
  have hn := neg_ne_zero.mpr (norm_pos_iff.mp hw)
  have hA := pull_error hn (hs.comp sq_top) h₁
  have hB := pull_error hn (ht.comp sq_top) h₂
  have ha := ((hA.const_smul (Flyout.left M)).add
    (hB.const_smul (Flyout.right M))).const_smul (M.G*M.total)
  simp only [smul_zero,add_zero] at ha
  apply ha.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  rw [field M f (sq_pos_of_pos hv),←sub_neg_eq_add _ (shift M W • W),←base M W]
  unfold wing tip
  simp only [Function.comp_def]
  module

end Tidal.LongRange

end ThreeBody.Space
