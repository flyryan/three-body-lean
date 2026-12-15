module

public import ThreeBody.SpaceFlyoutCoulombVariation

/-! # Comparison error is smaller than the first-order torque term -/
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
def Matched (f : ℝ → Triple3) (X : ℝ → E) : Prop :=
  Tendsto (fun t => t • (pair (f t)-X t)) atTop (𝓝 0)

lemma match_close (hx : RadialPhase.Close (fun t => pair (f t)) X) :
    Matched f X := by
  obtain ⟨C,_,hb⟩ := hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ),hb,
    (tendsto_const_nhds (x:=C) |>.div_atTop (tendsto_id (α:=ℝ))).eventually
      (gt_mem_nhds (pow_pos hε 3))] with t ht he hc
  rw [dist_zero_right,norm_smul_of_nonneg ht.le]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
  apply (pow_lt_pow_iff_left₀ (by positivity) hε.le (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow]
  apply lt_of_le_of_lt _ hc
  apply (mul_le_mul_of_nonneg_left he (pow_pos ht 3).le).trans_eq
  change t^3*(C/t^4) = C/t
  field_simp

lemma match_tracks (hx : Scattering.Tracks 2 (fun t => pair (f t)) X) :
    Matched f X := by
  obtain ⟨C,_,hb⟩ := hx
  refine squeeze_zero_norm' (a:=fun t : ℝ => C/t) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ),hb] with t ht he
  rw [norm_smul_of_nonneg ht.le]
  exact (mul_le_mul_of_nonneg_left he ht.le).trans_eq (by field_simp)

theorem matching (H : MaximalFlight M Q V D f) (h : Outcome D f) (hx : Repeats f X) :
    Matched f X := by
  by_cases hc : Detection.Hyperbolic M D f
  · obtain ⟨_,_,⟨K,l,hl⟩,_⟩ := Scattering.quantified H hc
    rw [hx.unique (RadialPhase.repeat_ellipse hl.matching)]
    exact match_tracks hl.position
  obtain ⟨_,_,_,_,_,_,_,hl,_,_,_,_,_,_,he,_⟩ :=
    RadialPhase.spatial (Ejection.journey H) h hc
  rw [hx.unique (RadialPhase.repeat_line (gm_pos M) hl he)]
  exact match_close he

end Tidal.LongRange

end ThreeBody.Space
