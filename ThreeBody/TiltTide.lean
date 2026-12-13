module

public import ThreeBody.TiltCoefficients
public import ThreeBody.ObliqueTimeCorrection

/-! # The tidal field along a rotating pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

lemma small_times_cos {f : ι → ℝ} {q : ι → Bodies E} (hf : Tendsto f L (𝓝 0))
    (M : Masses) (hq : ∀ i, triangle (q i)) :
    Tendsto (fun i => f i * cosine M (q i)) L (𝓝 0) := by
  have hh := hf.abs
  rw [abs_zero] at hh
  apply approach hh
  filter_upwards with i
  rw [sub_zero,abs_mul]
  exact (mul_le_mul_of_nonneg_left (cosine_bound M (hq i)) (abs_nonneg _)).trans
    (mul_one _).le

variable {D : ι → ReleaseData E M} {τ : ι → ℝ}
namespace Remote
variable (H : Remote L D)
include H

lemma torque_error (ht : ∀ i, τ i ∈ Ioo 0 (D i).T) :
    Tendsto (fun i => torqueCoeff M (D i).ε ((D i).q (τ i)) -
      3 * distant M * cosine M ((D i).q (τ i))) L (𝓝 0) := by
  have hw i := Ioo_subset_Icc_self (ht i)
  have hg := H.factor_limit hw
  have hl := (hg.mul ((H.scaled_radius hw).const_mul 2)).sub_const (3 * distant M)
  rw [show distant M * (3 / 2) * (2 * 1) - 3 * distant M = 0 by ring] at hl
  have hz := hg.mul ((H.scaled_gap hw).const_mul (asymmetry M))
  rw [mul_zero,mul_zero] at hz
  have hc := small_times_cos hl M (fun i => (D i).first.rank _ (Ioo_subset_Ico_self (ht i)))
  have hh := hc.add hz
  rw [add_zero] at hh
  apply hh.congr
  intro i
  unfold torqueCoeff
  ring

lemma radial_error (ht : ∀ i, τ i ∈ Ioo 0 (D i).T) :
    Tendsto (fun i => radialCoeff M (D i).ε ((D i).q (τ i)) -
      distant M * (1-3 * cosine M ((D i).q (τ i))^2)) L (𝓝 0) := by
  have hc := small_times_cos (H.torque_error ht) M
    (fun i => (D i).first.rank _ (Ioo_subset_Ico_self (ht i)))
  have hh := ((H.direct_limit (fun i => Ioo_subset_Icc_self (ht i))).sub_const
    (distant M)).sub hc
  rw [sub_self,sub_zero] at hh
  apply hh.congr
  intro i
  unfold radialCoeff
  ring

lemma close (d : ℝ) (hd : 0 < d) :
    ∀ᶠ i in L, Oblique.Close (D i).track (distant M) d := by
  unfold Oblique.Close
  apply every_site (fun i => Set.nonempty_Ioo.mpr (D i).first.time)
  intro τ ht
  filter_upwards [Metric.tendsto_nhds.mp (H.torque_error ht) d hd] with i hi
  rw [Real.dist_eq,sub_zero] at hi
  exact hi.le

lemma tidal (d : ℝ) (hd : 0 < d) :
    ∀ᶠ i in L, Oblique.Tidal (D i).track (distant M) d := by
  unfold Oblique.Tidal
  apply every_site (fun i => Set.nonempty_Ioo.mpr (D i).first.time)
  intro τ ht
  filter_upwards [Metric.tendsto_nhds.mp (H.radial_error ht) d hd] with i hi
  rw [Real.dist_eq,sub_zero] at hi
  exact hi.le

end Remote

end Far

end ThreeBody.Release
