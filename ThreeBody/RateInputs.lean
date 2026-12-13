module

public import ThreeBody.SharpBarrier

/-! # Physical inputs to the differential comparison -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open Round Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V Z : Bodies E} {b : E} {F : Gaps} {T t L : ℝ}
variable {P : Path E}

lemma Round.ref_pos (hz : triangle Z) (he : Uniform.equilateral Z) :
    0 < Uniform.d12 Z := by
  have hd := Uniform.sum_pos hz
  unfold Uniform.sumSq at hd
  linarith only [hd,he.1,he.2]

lemma Collapse.pressure (H : Collapse M Q b T V) (hq : triangle Q) :
    0 ≤ M.shapeRate Q V ∧ M.light*M.spread Q*Round.rate Q V ≤ 2*M.shapeRate Q V := by
  have hi := (H.gain_sign hq).1
  have hd := det_pos hq
  have hr : 0 ≤ Round.rate Q V :=
    div_nonneg (mul_nonneg (by norm_num) hi) (pow_pos (Round.half_pos hq) 3).le
  have hp : 0 ≤ M.shapeRate Q V :=
    div_nonneg (mul_nonneg M.factor_pos.le hi) (by positivity)
  refine ⟨hp,?_⟩
  linarith only [M.shape_rate_eq Q V hq,mul_le_mul_of_nonneg_right (M.large Q) hr,
    mul_le_mul_of_nonneg_right (score_range hq).2 hp]

namespace Flight
variable (H : Flight F.frame T P) (h : M.Represents F)
include H h

lemma drift_estimate_at {a : ℝ} (ht : t ∈ Ioo 0 T)
    (hq : triangle Q) (hz : triangle Z) (he : Uniform.equilateral Z)
    (ha : a ≤ score Q)
    (hx : P.x t = (F.project Q).1) (hy : P.y t = (F.project Q).2) :
    M.light*multiplier a * (1-score Q) * F.frame.V (P.x t) (P.y t) ≤
      P.driftRate F.frame (F.project Z).1 (F.project Z).2 t / Uniform.d12 Z := by
  apply (le_div_iff₀ (ref_pos hz he)).mpr
  have hu := M.force_spread_at h hq he ha
  rw [M.spread_eq h,M.spread_eq h,M.binding_eq h,← hx,← hy] at hu
  rw [mul_comm]
  exact hu.trans (H.drift_force _ _ ht)

lemma drift_estimate_physical (ht : t ∈ Ioo 0 T)
    (hq : triangle Q) (hz : triangle Z) (he : Uniform.equilateral Z)
    (hx : P.x t = (F.project Q).1) (hy : P.y t = (F.project Q).2) :
    M.light/2 * (1-score Q) * F.frame.V (P.x t) (P.y t) ≤
      P.driftRate F.frame (F.project Z).1 (F.project Z).2 t / Uniform.d12 Z := by
  have hh := H.drift_estimate_at h ht hq hz he (score_range hq).1.le hx hy
  rw [multiplier_zero] at hh
  linarith only [hh]

lemma drift_rule_at {a ρ : ℝ} (ht : t ∈ Ioo 0 T) (hl : 1 ≤ L)
    (hb : 2*P.h F.frame T*√(P.I T) ≤ (L-1)*kappa M)
    (C : Collapse M Q b t V) (hq : triangle Q)
    (hz : triangle Z) (he : Uniform.equilateral Z)
    (ha₀ : a ≤ score Q) (hρ : 0 < ρ) (hk : cost L ρ ≤ multiplier a)
    (hx : P.x t = (F.project Q).1) (hy : P.y t = (F.project Q).2)
    (hv : F.project V = (-P.v t,-P.w t))
    (hn : P.drift (F.project Z).1 (F.project Z).2 t / Uniform.d12 Z -
      M.light*ρ * (1-score Q)*P.radial t < 0) :
    0 ≤ P.driftRate F.frame (F.project Z).1 (F.project Z).2 t / Uniform.d12 Z -
      M.light*ρ*(Round.rate Q V*P.radial t+
        (1-score Q)*(F.frame.V (P.x t) (P.y t)+2*P.h F.frame T)) := by
  have hd := (H.radial_limit h ht hl hb).1
  have hi := H.positive_size (Ioo_subset_Ioc_self ht)
  have hs : P.radial t ^ 2 ≤ (L+1)*P.I t*F.frame.V (P.x t) (P.y t) := by
    have hh := P.kinetic_gap hi
    rw [H.speed ht] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hd hi.le]
  obtain ⟨hw,ha⟩ := C.pressure hq
  rw [M.spread_eq h,← hx,← hy] at ha
  have hu := binding_pos M (ordinary_triangle M hq)
  rw [M.binding_eq h,← hx,← hy] at hu
  rw [(H.restrict ht).shape_rate h hq he hx hy hv,
    mul_div_cancel_left₀ _ (ref_pos hz he).ne'] at hn
  exact sharp_barrier M.light_pos hi
    (sub_nonneg.mpr (score_range hq).2) hu hw ha
    (H.drift_estimate_at h ht hq hz he ha₀ hx hy) hd hs hρ hk hn

lemma drift_rule (ht : t ∈ Ioo 0 T) (hl : 1 ≤ L)
    (hb : 2*P.h F.frame T*√(P.I T) ≤ (L-1)*kappa M)
    (C : Collapse M Q b t V) (hq : triangle Q)
    (hz : triangle Z) (he : Uniform.equilateral Z)
    (hx : P.x t = (F.project Q).1) (hy : P.y t = (F.project Q).2)
    (hv : F.project V = (-P.v t,-P.w t))
    (hn : P.drift (F.project Z).1 (F.project Z).2 t / Uniform.d12 Z -
      coeff M.light L * (1-score Q)*P.radial t < 0) :
    0 ≤ P.driftRate F.frame (F.project Z).1 (F.project Z).2 t / Uniform.d12 Z -
      coeff M.light L*(Round.rate Q V*P.radial t+
        (1-score Q)*(F.frame.V (P.x t) (P.y t)+2*P.h F.frame T)) := by
  rw [base_coeff] at hn ⊢
  exact H.drift_rule_at h ht hl hb C hq hz he (score_range hq).1.le
    (div_pos one_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hl))) (base_cost hl)
    hx hy hv hn

end Flight
end ThreeBody
