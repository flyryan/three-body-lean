module

public import ThreeBody.OrbitDifferences
public import ThreeBody.ObliqueSync

/-! # All binary falls enter one common coordinate neighborhood for their entire duration -/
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

variable {D : ι → ReleaseData E M} {τ : ι → ℝ}
namespace Remote
variable (H : Remote L D)
include H

variable [CompleteSpace E] (hb : ∀ᶠ i in L, (D i).track.a (D i).T = 0)
include hb

lemma close_cosine (ht : ∀ i, τ i ∈ Ioo 0 (D i).T) :
    Tendsto (fun i => (D i).track.C (τ i)) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro d hd
  filter_upwards [H.window.binary_angle hb d hd] with i hi
  rw [Real.dist_eq,sub_zero]
  exact hi _ (Ioo_subset_Ico_self (ht i))

lemma close_spin (ht : ∀ i, τ i ∈ Ioo 0 (D i).T) :
    Tendsto (fun i => (D i).track.H (τ i)) L (𝓝 0) := by
  have hz := H.window.thin_cube.const_mul (Oblique.fallCap (cap M) (durationCap M))
  rw [mul_zero] at hz
  apply approach hz
  filter_upwards [H.window.fall hb] with i h
  rw [sub_zero]
  have ha := h.smallGap _ (ht i)
  have hh := h.spin_decay _ (ht i)
  have h₁ := h.bound
  have h₂ := h.time.trans_le h.cap
  have h₃ := h.small
  exact hh.trans (mul_le_of_le_one_right
    (by unfold Oblique.fallCap; positivity) (pow_le_one₀ ha.1.le ha.2.le))

lemma close_state (ht : ∀ i, τ i ∈ Ioo 0 (D i).T) :
    Tendsto (fun i => Chart.state M (D i) (τ i)) L (𝓝 Chart.origin) := by
  have hi (i) := Ioo_subset_Icc_self (ht i)
  exact H.thin.prodMk_nhds ((H.scaled_gap hi).prodMk_nhds ((H.scaled_radius hi).prodMk_nhds
    ((H.close_cosine hb ht).prodMk_nhds (H.close_spin hb ht))))

theorem in_patch {U : Set Chart.Point} (N : Chart.Patch M k U) :
    ∀ᶠ i in L, ∀ t ∈ Ioo 0 (D i).T, Chart.state M (D i) t ∈ U := by
  apply every_site (fun i => Set.nonempty_Ioo.mpr (D i).first.time)
  intro τ hτ
  exact H.close_state hb hτ N.near

end Remote

end Far

end ThreeBody.Release
