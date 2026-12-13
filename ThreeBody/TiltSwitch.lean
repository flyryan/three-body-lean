module

public import ThreeBody.TiltCritical

/-! # Which side of a binary the first alignment reaches -/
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

/-- Uniform in the initial angle, including initial angles approaching a line. -/
theorem sides (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0)) (hd : 0 < d) :
    ∀ᶠ i in L,
      (switch M+d ≤ tilt M (Z i) → InOrder (landing M (Z i)) 1) ∧
      (tilt M (Z i) ≤ switch M-d → InOrder (landing M (Z i)) (-1)) := by
  obtain ⟨D,hε,hC,_,_,hf,ho⟩ := normalized_family M hz
  have H : Remote L D := by simp only [Remote,hε]; exact he
  filter_upwards [H.clear,H.window.sides hd,endpoint M hz he] with i hg hi ht
  simp only [ReleaseData.track,hε,hC,hf] at hi
  have hm (k : ℝ) (hp : 0 < ‖x ((D i).q (D i).T)‖)
      (hc : cosine M (landing M (Z i)) = k) (hk : k^2 = 1) : InOrder (landing M (Z i)) k := by
    apply line_order M ht.1 ht.2 ((ho i).mp ((D i).end_regular hg hp))
    rw [hc,← sq,hk,← Real.sqrt_sq_eq_abs,hk,Real.sqrt_one]
  constructor
  · intro hu
    unfold tilt switch at hu
    have hv := hi.1 (by linarith only [hu])
    exact hm _ hv.1 hv.2 (by norm_num)
  intro hu
  unfold tilt switch at hu
  have hv := hi.2 (by linarith only [hu])
  exact hm _ hv.1 hv.2 (by norm_num)

/-- As soon as the limiting slope is separated from the switching slope,
the limiting sign predicts the middle body of each sufficiently remote release. -/
theorem oriented (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hc : Tendsto (fun i => tilt M (Z i)) L (𝓝 c)) (hp : c ≠ switch M) :
    ∀ᶠ i in L, InOrder (landing M (Z i)) (c-switch M) := by
  rcases hp.lt_or_gt with hn|hn
  · have hd := half_pos (sub_pos.mpr hn)
    filter_upwards [sides M hz he hd,
      hc.eventually (gt_mem_nhds (show c < switch M - (switch M - c)/2 by linarith))]
      with i hi ht
    have hw := hi.2 (le_of_lt ht)
    exact ⟨hw.1,fun h => False.elim ((sub_neg.mpr hn).not_ge h.le),
      fun _ => hw.2.2 (by norm_num)⟩
  have hd := half_pos (sub_pos.mpr hn)
  filter_upwards [sides M hz he hd,
    hc.eventually (lt_mem_nhds (show switch M + (c - switch M)/2 < c by linarith))]
    with i hi ht
  have hw := hi.1 (le_of_lt ht)
  exact ⟨hw.1,fun _ => hw.2.1 one_pos,fun h => False.elim ((sub_pos.mpr hn).not_ge h.le)⟩

theorem binary_localization (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0)) (hd : 0 < d) :
    ∀ᶠ i in L, PairHit (landing M (Z i)) → |tilt M (Z i) - switch M| < d := by
  filter_upwards [sides M hz he hd] with i hh hb
  have hn : ¬ Sundman.ordinary (landing M (Z i)) := by
    intro ho
    have hp := (Sundman.lengths ho).2.1
    simp [hb.1] at hp
  rw [abs_lt]
  exact ⟨Classical.byContradiction fun h => hn (hh.2 (by linarith [not_lt.mp h])).1,
    Classical.byContradiction fun h => hn (hh.1 (by linarith [not_lt.mp h])).1⟩

end Far

end ThreeBody.Release
