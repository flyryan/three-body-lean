module

public import ThreeBody.TiltSeries

/-! # The eighth power and a necessary angle law for actual binary collisions -/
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

/-- Leading slope of the starting cosine where the identities of
the middle and outer bodies switch. -/
def switch (M : Masses) := -(7 * asymmetry M) / 16
def tilt (M : Masses) (Q : Bodies E) := cosine M Q / ratio M Q

lemma switch_eq (M : Masses) :
    switch M = 7 * (M.m₂-M.m₃) / (16 * (M.m₂+M.m₃)) := by
  unfold switch asymmetry combined
  have := add_pos M.h₂ M.h₃
  field_simp
  ring

/-- A collision of exactly the designated pair, with body one distinct. -/
def PairHit (Q : Bodies E) := Q.2.1 = Q.2.2 ∧ Q.1 ≠ Q.2.1

variable [CompleteSpace E] {Z : ι → Bodies E}

lemma binary_gap (M : Masses) (hq : triangle Q) :
    remaining M Q = 0 ↔ (landing M Q).2.1 = (landing M Q).2.2 := by
  rw [remaining,div_eq_zero_iff,or_iff_left (inner_pos hq).ne',norm_eq_zero,x,rightGap,
    sub_eq_zero,eq_comm]

/-- The first alignment can itself be a collision. In that case no
velocity or angle is evaluated at the singular endpoint. -/
theorem binary_limit (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hb : ∀ᶠ i in L, (landing M (Z i)).2.1 = (landing M (Z i)).2.2) :
    Tendsto (fun i => tilt M (Z i)) L (𝓝 (switch M)) := by
  obtain ⟨D,hε,hC,_,ha,_,_⟩ := normalized_family M hz
  have H : Remote L D := by simp only [Remote,hε]; exact he
  have hh : ∀ᶠ i in L, (D i).track.a (D i).track.T = 0 := by
    filter_upwards [hb] with i hi
    exact (ha i).trans ((binary_gap M (hz i)).mpr hi)
  simpa only [tilt,ReleaseData.track,hC,hε,switch,neg_mul] using H.window.binary_limit hh

/-- The initial cosine may shrink on the same scale as the separation ratio.
When the displayed coefficient vanishes, this gives a smaller remainder only. -/
theorem eighth (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hc : Tendsto (fun i => tilt M (Z i)) L (𝓝 c)) :
    Tendsto (fun i => remaining M (Z i) / ratio M (Z i)^8) L
      (𝓝 (amplitude M ^2 * (c-switch M)^2 / 2)) := by
  obtain ⟨D,hε,hC,_,ha,_,_⟩ := normalized_family M hz
  have H : Remote L D := by simp only [Remote,hε]; exact he
  have hh : Tendsto (fun i => (D i).track.C 0 / (D i).track.ε) L (𝓝 c) := by
    simp only [ReleaseData.track,hC,hε]; exact hc
  simpa only [amplitude,switch,neg_div,sub_neg_eq_add,ReleaseData.track,ha,hε] using
    (H.window.layer le_rfl hh).gap_limit

theorem perpendicular (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hc : ∀ i, ⟪x (Z i), y M (Z i)⟫ = 0) :
    Tendsto (fun i => remaining M (Z i) / ratio M (Z i)^8) L
      (𝓝 (amplitude M ^2 * switch M ^2 / 2)) := by
  have hh : Tendsto (fun i => tilt M (Z i)) L (𝓝 0) := by
    simp only [tilt,cosine,hc,zero_div]; exact tendsto_const_nhds
  simpa only [zero_sub,neg_sq] using eighth M hz he hh

end Far

end ThreeBody.Release
