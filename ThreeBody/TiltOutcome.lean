module

public import ThreeBody.TiltScale

/-! # Predictions expressed in terms of the original three starting positions -/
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

/-- The two-body collision time for a unit initial separation. -/
def freeFall (M : Masses) := π / (2 * √(2*strength M))
def amplitude (M : Masses) := 15 * π * distant M / (16 * strength M)
def gapFactor (M : Masses) (c : ℝ) := amplitude M ^ 2 * c^2 * (1+|c|)/2
def timeFactor (M : Masses) (c : ℝ) :=
  11 * π * distant M * (3*c^2-1) / (64 * strength M * √(2*strength M))

lemma amplitude_pos (M : Masses) : 0 < amplitude M := by
  have := strength_pos M
  have := distant_pos M
  unfold amplitude
  positivity

lemma gapFactor_pos (M : Masses) (hc : c ≠ 0) : 0 < gapFactor M c := by
  have := amplitude_pos M
  unfold gapFactor
  positivity

variable [CompleteSpace E] {Z : ι → Bodies E}

structure Outcome (L : Filter ι) (M : Masses) (Z : ι → Bodies E) (c : ℝ) : Prop where
  order : ∀ᶠ i in L, Sundman.ordinary (landing M (Z i)) ∧
    c * cosine M (landing M (Z i)) = |c|
  gap : Tendsto (fun i => remaining M (Z i) / ratio M (Z i)^6) L (𝓝 (gapFactor M c))
  duration : Tendsto (fun i => scaledTime M (Z i)) L (𝓝 (freeFall M))
  shift : Tendsto (fun i => (scaledTime M (Z i) - freeFall M) / ratio M (Z i)^3) L
    (𝓝 (timeFactor M c))

/-- Every sequence of actual triangular starts supplies a family of tracks.
No terminal velocity or information about collision is an input. -/
lemma normalized_family (M : Masses) (hz : ∀ i, triangle (Z i)) :
    ∃ D : ι → ReleaseData E M,
      (∀ i, (D i).ε = ratio M (Z i)) ∧
      (∀ i, cosine M ((D i).q 0) = cosine M (Z i)) ∧
      (∀ i, (D i).T = scaledTime M (Z i)) ∧
      (∀ i, ‖x ((D i).q (D i).T)‖ = remaining M (Z i)) ∧
      (∀ i, cosine M ((D i).q (D i).T) = cosine M (landing M (Z i))) ∧
      (∀ i, Sundman.ordinary ((D i).q (D i).T) ↔ Sundman.ordinary (landing M (Z i))) := by
  choose D hq ht he using fun i => normalize M (hz i)
  have ha (i) := inner_pos (hz i)
  refine ⟨D,?_,?_,ht,?_,?_,?_⟩
  · intro i
    rw [ReleaseData.ε,hq,scale_radius _ _ (inv_pos.mpr (ha i)),ratio,
      mul_inv,inv_inv,div_eq_mul_inv]
  · intro i
    rw [hq,scale_cosine _ _ (inv_pos.mpr (ha i))]
  · intro i
    rw [he,scale_length _ (ha i),remaining]
  · intro i
    rw [he,scale_cosine _ _ (inv_pos.mpr (ha i))]
  intro i
  rw [he,scale_ordinary _ (inv_pos.mpr (ha i))]

theorem acute (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hc : Tendsto (fun i => cosine M (Z i)) L (𝓝 c)) (hp : c ∈ Ioo (0:ℝ) 1) :
    Outcome L M Z c := by
  obtain ⟨D,hε,hC,hT,ha,hf,ho⟩ := normalized_family M hz
  have H : Remote L D := by simp only [Remote,hε]; exact he
  have h₀ : Tendsto (fun i => cosine M ((D i).q 0)) L (𝓝 c) := by
    simp only [hC]; exact hc
  have A := H.family h₀ hp
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [H.ordinary h₀ hp] with i hi
    exact ⟨(ho i).mp hi.1, by rw [← hf,hi.2,mul_one,abs_of_pos hp.1]⟩
  · simpa only [ReleaseData.track,ha,hε,gapFactor,amplitude,abs_of_pos hp.1] using A.gap_limit
  · simpa only [ReleaseData.track,hT,freeFall] using A.time_limit
  simpa only [ReleaseData.track,hT,hε,freeFall,timeFactor] using A.time_correction H.tidal

end Far

end ThreeBody.Release
