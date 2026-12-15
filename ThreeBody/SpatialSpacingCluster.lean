module

public import ThreeBody.SpatialSpacingRational

/-! # All limiting ratios, including collision-free rational samples -/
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

variable {c y : ℝ} (H : Curve φ)

def Attains (u : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto u atTop (𝓝[>] H.tuned) ∧
  (∀ n, |u n| ≤ 1/100) ∧
  ∀ G : ∀ n, Sweep (φ (u n)) (u n),
    Tendsto (fun n => closest (G n)/(u n-H.tuned)^3) atTop (𝓝 a)

variable {H} (g : Laws H c)
include g

theorem upper_cluster {u : ℕ → ℝ} (hu : Attains H u y) :
    y ∈ Icc 0 (quadratic H/c) := by
  let G := fun n => Classical.choice (H.pull (hu.2.1 n))
  have ht := hu.2.2 G
  constructor
  · refine ge_of_tendsto ht ?_
    filter_upwards [hu.1.eventually self_mem_nhdsWithin] with n hn
    have hp : H.tuned < u n := hn
    have hs : 0 ≤ closest (G n) :=
      le_trans (by positivity) (H.all_time (G n)).1
    exact div_nonneg hs (pow_nonneg (sub_nonneg.mpr hp.le) _)
  by_contra! h
  let ε := (y-quadratic H/c)/2
  have he : 0 < ε := by unfold ε;linarith only [h]
  have hv := hu.1.eventually (right_bound g he)
  obtain ⟨n,hn,hh⟩ := (hv.and (ht.eventually
    (lt_mem_nhds (show quadratic H/c+ε < y by unfold ε;linarith only [h])))).exists
  exact (hn (G n)).not_ge hh.le

/-- Every intermediate normalized value occurs on a sequence made
entirely of rational transverse velocities without collisions. -/
theorem rational_cluster (hy : y ∈ Icc 0 (quadratic H/c)) :
    ∃ u : ℕ → ℝ, Attains H u y ∧
      (∀ n, u n ∉ H.spectrum) ∧ ∀ n, ∃ r : ℚ, u n = r := by
  let b := quadratic H/c
  have hb : 0 < b := div_pos (quadratic_bounds H g.smooth).1 g.positive
  let x := √(y/b)/2
  have hx : 0 ≤ x := by unfold x;positivity
  have ht : x ≤ 1/2 := by
    have he := (div_le_one hb).mpr hy.2
    have h := Real.sqrt_le_sqrt he
    rw [Real.sqrt_one] at h
    exact div_le_div_of_nonneg_right h two_pos.le
  obtain ⟨v,hv,hh,hr⟩ := rational_series H hx ht
  have hw : ∀ n, v n ∈ Icc (0:ℝ) 1 := fun n => Ioo_subset_Icc_self (hv n)
  refine ⟨fun n => place H n (v n),⟨tendsto_nhdsWithin_iff.mpr ⟨converges H hw,
    Eventually.of_forall fun n => (safe H n (hv n)).1⟩,fun n => in_domain H n (hw n),?_⟩,
    fun n => (safe H n (hv n)).2,hr⟩
  intro G
  have h := profile g hw hh G
  have he : b*(2*min x (1-x))^2 = y := by
    rw [min_eq_left (by linarith only [ht] : x ≤ 1-x)]
    unfold x
    rw [mul_div_cancel₀ _ two_ne_zero,Real.sq_sqrt (div_nonneg hy.1 hb.le)]
    exact mul_div_cancel₀ _ hb.ne'
  rw [←he]
  exact h

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
