module

public import ThreeBody.SpatialBarrier

/-! # The sphere cannot approach either excluded face in finite parameter time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

lemma barrier_pack (p : Phase) (t : ℝ) : barrier (pack p t) = height p t ^ 3 * R p := by
  rw [barrier,pack,R_smul]
  ring

lemma barrier_le_R (p : Phase) (t : ℝ) : barrier (pack p t) ≤ R p := by
  rw [barrier_pack]
  exact mul_le_of_le_one_left (R_nonneg p)
    (pow_le_one₀ (height_pos p t).le (height_le p t))

lemma barrier_le_height (p : Phase) (t : ℝ) : barrier (pack p t) ≤ height p t := by
  apply mul_le_of_le_one_right (height_pos p t).le
  have hh := pack_unit p t
  unfold sizeSq at hh
  linarith only [hh,sq_nonneg (height p t),sq_nonneg (pack p t).2.1,
    sq_nonneg ‖(pack p t).1.2.1‖,sq_nonneg ‖(pack p t).1.2.2.1‖,sq_nonneg ‖(pack p t).1.2.2.2‖]

lemma barrier_time (h : k ≤ barrier (pack p t)) (hk : 0 < k) : t ≤ 1 / k := by
  have hh := h.trans (barrier_le_height p t)
  have hu := ((norm_fst_le (pack p t).2).trans (norm_snd_le (pack p t))).trans (pack_norm p t)
  change ‖height p t * t‖ ≤ 1 at hu
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (height_pos p t)] at hu
  apply (le_div_iff₀ hk).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self t) hk.le).trans
    ((mul_le_mul_of_nonneg_right hh (abs_nonneg t)).trans hu)

namespace Run
variable (H : Run M e z)
include H

lemma barrier_pos (u : ℝ) : 0 < barrier (curve M e z u) :=
  mul_pos (height_pos _ _) (H.curve_R u)

lemma log_barrier (u : ℝ) :
    HasDerivAt (fun t => Real.log (barrier (curve M e z t)))
      (reading M e z u * factorRate M e (curve M e z u)) u := by
  have hh := (barrier_deriv (H.curve_deriv u)).log (H.barrier_pos u).ne'
  rwa [mul_div_cancel_right₀ _ (H.barrier_pos u).ne'] at hh

lemma meter_floor (hb : BddAbove (range (meter M e z))) :
    ∃ b > 0, ∀ t ≥ 0, b ≤ barrier (curve M e z t) := by
  obtain ⟨k,hk⟩ := hb
  obtain ⟨c,hc,h⟩ := factor_bounded M e
  have hh (u : ℝ) := (H.log_barrier u).sub ((H.meter_deriv u).const_mul c)
  have hm := monotone_of_deriv_nonneg (fun u => (hh u).differentiableAt)
    (fun u => by
      rw [(hh u).deriv,mul_comm c,sub_nonneg]
      exact mul_le_mul_of_nonneg_left (h _ (pack_norm _ _)) (H.reading_pos u).le)
  refine ⟨Real.exp (Real.log (barrier (curve M e z 0)) + c*k),Real.exp_pos _,?_⟩
  intro t ht
  apply (Real.le_log_iff_exp_le (H.barrier_pos t)).mp
  have h₁ := hm ht
  simp only [Pi.sub_apply,meter_zero,mul_zero,sub_zero] at h₁
  have h₂ := mul_le_mul_of_nonpos_left (hk (mem_range_self t)) hc
  linarith only [h₁,h₂]

end Run

end ThreeBody.Space
