module

public import ThreeBody.PairOuter

/-! # Leading displacement of the outer Jacobi coordinate -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

namespace Sample
variable (D : Sample M)

/-- A positive loss in the distance from the third body to the pair center,
in units of the square of the initial fraction. -/
def displacement (t : ℝ) :=
  (centerGap M D.P 0 - centerGap M D.P t) / D.ε^2

def shrink (t : ℝ) := (1 - normalized D.P t) / D.ε

lemma sampled (ht : t ∈ Ioc 0 D.T) :
    ∃ u ∈ Ioo 0 t, D.displacement t =
      outerField M (D.P.x u) (normalized D.P u) * t^2 / 2 := by
  obtain ⟨u,hu,h⟩ := D.fall.displacement ht
  refine ⟨u,hu,?_⟩
  have hp := D.fall.small
  rw [displacement,h,ε]
  field_simp

lemma scaled_span (t : ℝ) :
    normalized D.P t =
      1 - share M * D.ε * (1 - D.motion.a t) - D.ε ^ 3 * D.displacement t := by
  have hp := D.pos
  have h₀ : gap D.P 0 = 1 := D.fall.unit
  have hs : D.ε * D.P.r 0 = 1 := D.fall.span_start
  change D.ε * D.P.r t = 1 - share M * D.ε * (1 - gap D.P t) - D.ε^3 * D.displacement t
  simp only [displacement,centerGap,h₀]
  field_simp
  linear_combination hs

lemma shrink_eq (t : ℝ) :
    D.shrink t = share M * (1-D.motion.a t) + D.ε^2 * D.displacement t := by
  have hp := D.pos
  rw [shrink,D.scaled_span]
  field_simp
  ring

end Sample

variable {ι : Type*} {L : Filter ι} {D : ι → Sample M} {z : ι → ℝ}
namespace Thin
variable (H : Thin L D)
include H

lemma along {f : ℝ × ℝ × ℝ → ℝ} (hc : ContinuousAt f (0,0,1))
    (he : f (0,0,1) = v) (hz : ∀ᶠ i in L, z i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => f ((D i).ε, (D i).P.x (z i), normalized (D i).P (z i))) L (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hz,H.uniform hc he (half_pos hδ)] with i hi h
  rw [Real.dist_eq]
  exact (h _ hi).trans_lt (half_lt_self hδ)

lemma field (hz : ∀ᶠ i in L, z i ∈ Icc 0 (D i).T) :
    Tendsto (fun i => outerField M ((D i).P.x (z i)) (normalized (D i).P (z i))) L
      (𝓝 (M.G * M.total)) := by
  apply H.along (f := fun z => outerField M z.2.1 z.2.2) _ _ hz
  · unfold outerField
    fun_prop (disch := norm_num)
  simp [outerField]

lemma displacement (hz : ∀ i, z i ∈ Ioc 0 (D i).T) (ht : Tendsto z L (𝓝 t)) :
    Tendsto (fun i => (D i).displacement (z i)) L (𝓝 (M.G * M.total * t^2 / 2)) := by
  choose u hu hf using fun i => (D i).sampled (hz i)
  have hc : ∀ᶠ i in L, u i ∈ Icc 0 (D i).T :=
    Eventually.of_forall fun i => ⟨(hu i).1.le,(hu i).2.le.trans (hz i).2⟩
  exact (((H.field hc).mul (ht.pow 2)).div_const 2).congr fun i => (hf i).symm

theorem final_loss : Tendsto (fun i => (D i).displacement (D i).T) L
    (𝓝 (M.G * M.total * freeTime M ^ 2 / 2)) :=
  H.displacement (fun i => right_mem_Ioc.mpr (D i).fall.time) H.duration

end Thin

end ThreeBody.Release.EndGap
