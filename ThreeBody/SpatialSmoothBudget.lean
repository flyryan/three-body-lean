module

public import ThreeBody.SpatialSmoothRate

/-! # Closing the error estimate for two secants at a fixed terminal time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
variable {p q : ℝ × ℝ}

lemma compare_end (hp : ∀ t ∈ Icc 0 T, HasDerivAt (flowQuot z p) (rateQuot F z p t) t)
    (hq : ∀ t ∈ Icc 0 T, HasDerivAt (flowQuot z q) (rateQuot F z q t) t)
    (hT : 0 ≤ T) (hi : ‖flowQuot z p 0 - flowQuot z q 0‖ ≤ δ)
    (hm : ∀ t ∈ Icc 0 T, ‖rateQuot F z p t - rateQuot F z q t‖ ≤
      K * ‖flowQuot z p t-flowQuot z q t‖ + η) :
    ‖flowQuot z p T-flowQuot z q T‖ ≤ gronwallBound δ K η T := by
  have h (t : ℝ) (ht : t ∈ Icc 0 T) := (hp t ht).sub (hq t ht)
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:=fun t => flowQuot z p t-flowQuot z q t)
    (f':=fun t => rateQuot F z p t-rateQuot F z q t)
    (K:=K) (ε:=η) (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    hi (fun t ht => hm t (Ico_subset_Icc_self ht)) T (right_mem_Icc.mpr hT)
  rwa [sub_zero] at hh

lemma budget (hK : 0 < K) (he : 0 < ε) (T B : ℝ) :
    ∃ δ > 0, gronwallBound (2*δ) K (2*(δ*B)) T < ε := by
  have h : Continuous fun δ : ℝ => gronwallBound (2*δ) K (2*(δ*B)) T := by
    simp only [gronwallBound_of_K_ne_0 hK.ne']
    fun_prop
  have h₀ := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [mul_zero,zero_mul,gronwallBound_ε0_δ0] at h₀
  exact ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    (h₀.eventually (gt_mem_nhds he))).exists

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
