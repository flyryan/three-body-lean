module

public import ThreeBody.SpatialSpacingPosition

/-! # The sixth power of the pass number resolves the all-time closest approach -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {c x : ℝ} (H : Curve φ)

def multiplier (G : Sweep (φ k) k) :=
  if H.margin k = 0 then quadratic H else closest G / (H.margin k)^2

lemma multiplier_exact (G : Sweep (φ k) k) :
    multiplier H G*(H.margin k)^2 = closest G := by
  by_cases hz : H.margin k=0
  · have he := H.all_time G
    change _ ≤ closest G ∧ closest G ≤ _ at he
    simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at he
    simp [hz,le_antisymm he.2 he.1]
  rw [multiplier,ite_eq_right hz,div_mul_cancel₀ _ (pow_ne_zero _ hz)]

lemma multiplier_limit (hv : ContDiffAt ℝ 1 φ H.tuned) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 H.tuned)) (G : ∀ n, Sweep (φ (u n)) (u n)) :
    Tendsto (fun n => multiplier H (G n)) atTop (𝓝 (quadratic H)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hu.eventually (Variation.all_time H hv (by positivity : 0 < ε/2))]
    with n hn
  by_cases hz : H.margin (u n) = 0
  · rw [multiplier,ite_eq_left hz,dist_self];exact he
  have hp := sq_pos_of_ne_zero hz
  have h₁ := (le_div_iff₀ hp).mpr (hn (G n)).1
  have h₂ := (div_le_iff₀ hp).mpr (hn (G n)).2
  rw [multiplier,ite_eq_right hz,Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂,he]

variable {H} (g : Laws H c)
include g

lemma sixth {u : ℕ → ℝ} (hx : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (hu : Tendsto u atTop (𝓝 x))
    (G : ∀ n, Sweep (φ (place H n (u n))) (place H n (u n))) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^6 * closest (G n)) atTop
      (𝓝 (quadratic H * (min x (1-x) * (2*c))^2)) := by
  have hf := multiplier_limit H g.smooth (converges H hx) G
  have h := hf.mul (((hu.min (hu.const_sub 1)).mul g.spacing).pow 2)
  refine h.congr fun n => ?_
  rw [←multiplier_exact H (G n),margin_between H n (hx n)]
  ring

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
