module

public import ThreeBody.OrbitCubic

/-! # The gap left by an angle tuned to within the cubic correction -/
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

variable [CompleteSpace E] {Z : ι → Bodies E}

theorem twelfth (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hw : Tendsto (fun i => adjusted M (ratio M (Z i)) (cosine M (Z i))) L (𝓝 c)) :
    Tendsto (fun i => remaining M (Z i) / ratio M (Z i)^12) L
      (𝓝 (amplitude M ^2 * (c-bend M)^2 / 2)) := by
  obtain ⟨D,hε,hC,_,ha,_,_⟩ := normalized_family M hz
  have H : Remote L D := by simp only [Remote,hε]; exact he
  have hh : Tendsto (fun i => Oblique.offset (D i).track (asymmetry M)) L (𝓝 c) := by
    simp only [Oblique.offset,ReleaseData.track,hC,hε]
    exact hw
  simpa only [ReleaseData.track,ha,hε,amplitude,bend] using H.window.twelfth H.profiles hh

lemma twelfth_order (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hw : Tendsto (fun i => adjusted M (ratio M (Z i)) (cosine M (Z i))) L (𝓝 c))
    (hc : c ≠ bend M) :
    ∀ᶠ i in L, InOrder (landing M (Z i)) (c-bend M) := by
  obtain ⟨D,hε,hC,_,_,hf,ho⟩ := normalized_family M hz
  have H : Remote L D := by simp only [Remote,hε]; exact he
  have hh : Tendsto (fun i => Oblique.offset (D i).track (asymmetry M)) L (𝓝 c) := by
    simp only [Oblique.offset,ReleaseData.track,hC,hε]
    exact hw
  rcases hc.lt_or_gt with h|h
  · filter_upwards [H.clear,endpoint M hz he,H.window.twelfth_neg H.profiles hh h]
      with i hg ht hi
    apply line_order M ht.1 ht.2 ((ho i).mp ((D i).end_regular hg hi.1))
    rw [← hf,show cosine M ((D i).q (D i).T) = -1 from hi.2,
      abs_of_neg (sub_neg.mpr h),mul_neg_one]
  filter_upwards [H.clear,endpoint M hz he,H.window.twelfth_pos H.profiles hh h]
    with i hg ht hi
  apply line_order M ht.1 ht.2 ((ho i).mp ((D i).end_regular hg hi.1))
  rw [← hf,show cosine M ((D i).q (D i).T) = 1 from hi.2,
    abs_of_pos (sub_pos.mpr h),mul_one]

/-- The first approximation misses a true collision whenever the two
close masses are unequal. It predicts which mass ends up in the middle. -/
theorem linear_miss (hm : M.m₂ ≠ M.m₃) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hw : ∀ᶠ i in L, cosine M (Z i) = ratio M (Z i) * switch M) :
    0 < amplitude M ^ 2 * bend M ^ 2 / 2 ∧
    Tendsto (fun i => remaining M (Z i) / ratio M (Z i)^12) L
      (𝓝 (amplitude M ^2 * bend M ^2 / 2)) ∧
    ∀ᶠ i in L, InOrder (landing M (Z i)) (-bend M) := by
  have hb : (0:ℝ) ≠ bend M :=
    hm.lt_or_gt.elim (fun h => (bend_pos h).ne) (fun h => (bend_neg h).ne')
  have hh : Tendsto (fun i => adjusted M (ratio M (Z i)) (cosine M (Z i))) L (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with i hi
    rw [adjusted,hi,switch]
    ring
  have hp := amplitude_pos M
  have hu := sq_pos_of_ne_zero hb.symm
  refine ⟨by positivity,?_,?_⟩
  · simpa only [zero_sub,neg_sq] using twelfth M hz he hh
  simpa only [zero_sub] using twelfth_order M hz he hh hb

end Far

end ThreeBody.Release
