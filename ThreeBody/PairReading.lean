module

public import ThreeBody.PairRecord
public import ThreeBody.PowerTimeCorrection

/-! # The endpoint laws in the original length, energy and time units -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open EndGap Hill Slice

def responseTime (M : Masses) := 11 * π * thirdGM M / (32 * pairGM M * √(2 * pairGM M))

lemma responseTime_pos (M : Masses) : 0 < responseTime M := by
  have := pairGM_pos M
  have := thirdGM_pos M
  unfold responseTime
  positivity

def fraction (s : Triple) := spacing .two s

/-- Left to right, bodies one, two and three. The close pair consists of
one and two. All statements refer to the limiting records of first falls. -/
structure Endpoint (L : Filter ι) (M : Masses) (h : ℝ)
    (s : ι → Triple) (t : ι → ℝ) (u : ι → Triple) : Prop where
  small : Tendsto (fun i => fraction (s i)) L (𝓝 0)
  initial : Tendsto (fun i => (s i).1) L (𝓝 (EndGap.binding M / h))
  sixth : Tendsto (fun i => (u i).1 / (s i).1 / fraction (s i) ^ 6) L
    (𝓝 (coefficient M))
  seventh : Tendsto (fun i => fraction (u i) / fraction (s i) ^ 7) L
    (𝓝 (coefficient M))
  product : Tendsto (fun i => (u i).1 * (u i).2.2 ^ 6) L
    (𝓝 (coefficient M * (EndGap.binding M / h) ^ 7))
  duration : Tendsto t L (𝓝 (freeTime M * factor (EndGap.binding M / h)))
  correction : Tendsto (fun i => (t i / factor (s i).1 - freeTime M) / fraction (s i)^3) L
    (𝓝 (responseTime M))

variable {D : ι → Sample M} {src dst : ι → Triple} {clock : ι → ℝ}

theorem read_endpoint (hh : 0 < h) (hm : ∀ i, Matches h (src i) (clock i) (dst i) (D i))
    (hs : Tendsto (fun i => fraction (src i)) L (𝓝 0)) :
    Endpoint L M h src clock dst := by
  have H : Thin L D := hs.congr fun i => (hm i).initial.symm
  have hi : Tendsto (fun i => (src i).1) L (𝓝 (EndGap.binding M / h)) := by
    apply (H.energy.div_const h).congr
    intro i
    rw [(hm i).energy,mul_div_cancel_right₀ _ hh.ne']
  refine ⟨hs,hi,?_,?_,?_,?_,?_⟩
  · apply H.sixth.congr
    intro i
    rw [(hm i).gap,(hm i).initial,mul_div_cancel_left₀ _ (hm i).pos.ne']
    rfl
  · apply H.seventh.congr
    intro i
    rw [(hm i).final,(hm i).initial]
    rfl
  · apply (H.product.mul (hi.pow 7)).congr
    intro i
    rw [(hm i).gap,(hm i).span]
    ring
  · apply (H.duration.mul (factor_cont.continuousAt.tendsto.comp hi)).congr
    intro i
    simp only [Function.comp_apply,(hm i).time]
    exact div_mul_cancel₀ _ (factor_pos (hm i).pos).ne'
  have ht : Tendsto (fun i => ((D i).T - freeTime M) / (D i).ε^3) L
      (𝓝 (responseTime M)) := H.family.time_correction H.tidal
  apply ht.congr
  intro i
  rw [(hm i).time,(hm i).initial]
  rfl

theorem endpoint_of_record (hh : 0 < h) (x : ι → graph A M h)
    (hf : ∀ i, Hill.positive (finish (x i))) (hb : ∀ i, between .two (source (x i)))
    (hs : Tendsto (fun i => fraction (source (x i))) L (𝓝 0)) :
    Endpoint L M h (source ∘ x) (duration ∘ x) (finish ∘ x) := by
  choose D hm using fun i => sample_of_record hh (x i) (hf i) (hb i)
  exact read_endpoint hh hm hs

end Edge

end ThreeBody.Release
