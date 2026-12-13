module

public import ThreeBody.TiltComparison
public import ThreeBody.ObliqueAllTime

/-! # A single signed expansion for all noncollinear orientations -/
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

def correction (M : Masses) (c e : ℝ) := c + e * (7*asymmetry M/16) * (1-5*c^2)

variable [CompleteSpace E] {Z : ι → Bodies E}

def side (M : Masses) (Q : Bodies E) :=
  if 0 < remaining M Q then cosine M (landing M Q) else 0

def signedError (M : Masses) (Q : Bodies E) :=
  (side M Q * √(remaining M Q) / ratio M Q ^ 3 -
    amplitude M * √((1+|cosine M Q|)/2) * correction M (cosine M Q) (ratio M Q)) / ratio M Q

def gapError (M : Masses) (Q : Bodies E) :=
  (remaining M Q / ratio M Q ^ 6 - amplitude M ^ 2 * ((1+|cosine M Q|)/2) *
    correction M (cosine M Q) (ratio M Q) ^ 2) / ratio M Q

def timeError (M : Masses) (Q : Bodies E) :=
  (scaledTime M Q - freeFall M) / ratio M Q ^ 3 - timeFactor M (cosine M Q)

/-- No angle limit or angular margin is imposed. Every formula uses the angle
of the actual starting triangle. The separation scale may vary independently. -/
theorem all_angles (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0)) :
    Tendsto (fun i => signedError M (Z i)) L (𝓝 0) ∧
    Tendsto (fun i => gapError M (Z i)) L (𝓝 0) ∧
    Tendsto (fun i => timeError M (Z i)) L (𝓝 0) ∧
    Tendsto (fun i => remaining M (Z i) / ratio M (Z i)^6 -
      gapFactor M (cosine M (Z i))) L (𝓝 0) ∧
    Tendsto (fun i => scaledTime M (Z i)) L (𝓝 (freeFall M)) := by
  obtain ⟨D,hε,hC,hT,ha,hf,_⟩ := normalized_family M hz
  have H : Remote L D := by simp only [Remote,hε]; exact he
  have W := H.window
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [signedError,side,amplitude,correction,Oblique.factor,Oblique.side,
      ReleaseData.track,hε,hC,ha,hf] using W.signed_expansion
  · simpa only [gapError,amplitude,correction,Oblique.factor,ReleaseData.track,hε,hC,ha]
      using W.gap_expansion
  · simpa only [timeError,scaledTime,freeFall,timeFactor,ReleaseData.track,hε,hC,hT]
      using W.time_correction H.tidal
  · apply W.gap_leading.congr
    intro i
    simp only [ReleaseData.track,hε,hC,ha,gapFactor,amplitude]
    ring
  simpa only [ReleaseData.track,hT,freeFall] using W.time_limit

/-- A single smallness threshold works for all starting triangles,
no matter how close to a line or a binary. -/
theorem uniform_errors (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Masses) (hd : 0 < d) :
    ∃ e₀ > 0, ∀ Q : Bodies E, triangle Q → ratio M Q < e₀ →
      |signedError M Q| < d ∧ |gapError M Q| < d ∧ |timeError M Q| < d := by
  obtain ⟨hs,hg,ht,_⟩ := all_angles M (fun Q : Starts E => Q.property) (tends E M)
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ Q : Bodies E, triangle Q → ratio M Q = e →
      |signedError M Q| < d ∧ |gapError M Q| < d ∧ |timeError M Q| < d := by
    apply uniform M
    filter_upwards [Metric.tendsto_nhds.mp hs d hd,Metric.tendsto_nhds.mp hg d hd,
      Metric.tendsto_nhds.mp ht d hd] with Q h₁ h₂ h₃
    simpa only [Real.dist_eq,sub_zero] using And.intro h₁ (And.intro h₂ h₃)
  obtain ⟨e₀,he,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  exact ⟨e₀,he,fun Q hq hl => hi ⟨ratio_pos M hq,hl⟩ Q hq rfl⟩

end Far

end ThreeBody.Release
