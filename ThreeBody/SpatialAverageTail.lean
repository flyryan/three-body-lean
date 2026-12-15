module

public import ThreeBody.SpatialAveragePrimitive

/-! # Integrating a vanishing error in the rescaled torque -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

lemma small_tail {g : ℝ → E} (hl : Tendsto g atTop (𝓝 0))
    (hd : ∀ᶠ t in atTop, DifferentiableAt ℝ g t)
    (he : Tendsto (fun t => t^3 • deriv g t) atTop (𝓝 0)) :
    Tendsto (fun t => t^2 • g t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (hd.and (Metric.tendsto_nhds.mp he ε hε)))
  have h₀ : ∀ t ≥ T, 0 < t := fun t ht => (hT t ht).1
  have hh (t : ℝ) (ht : T ≤ t) : ∃ w, HasDerivAt g w t ∧ ‖w‖ ≤ ε/t^(2+1) := by
    obtain ⟨hp,hg,hb⟩ := hT t ht
    refine ⟨_,hg.hasDerivAt,?_⟩
    rw [dist_zero_right,norm_smul_of_nonneg (pow_pos hp _).le,mul_comm] at hb
    exact (le_div_iff₀ (by positivity)).mpr hb.le
  obtain ⟨W,hW,hb⟩ := BoundedPair.power_tail (p:=fun t => t) (q:=fun _ => 1)
    (n:=2) (by decide) hε one_pos h₀ tendsto_id (fun _ _ => le_rfl) (fun t _ => hasDerivAt_id' t) hh
  have hw := tendsto_nhds_unique hW hl
  subst W
  filter_upwards [eventually_ge_atTop T] with t ht
  have hp := h₀ t ht
  have hc := hb t ht
  rw [zero_sub,norm_neg,Nat.cast_ofNat,mul_one] at hc
  rw [dist_zero_right,norm_smul_of_nonneg (sq_nonneg t)]
  have hu := (le_div_iff₀ (by positivity)).mp hc
  nlinarith only [hu,hε]

lemma vanish {P : ℝ → E} (hb : ∃ K, ∀ t, ‖P t‖ ≤ K) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun t : ℝ => (t^n)⁻¹ • P t) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hb
  refine squeeze_zero_norm' (a:=fun t : ℝ => K/t^n) ?_
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ (t^n)⁻¹),mul_comm,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hK t) (by positivity)

end Tidal.Average

end ThreeBody.Space
