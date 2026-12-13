module

public import ThreeBody.PairData

/-! # Uniform estimates up to the moving final point -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

variable {ι : Type*} {L : Filter ι} {D : ι → Sample M}

def Thin (L : Filter ι) (D : ι → Sample M) :=
  Tendsto (fun i => (D i).ε) L (𝓝 0)

namespace Thin
variable (H : Thin L D)
include H

lemma small : Tendsto (fun i => (D i).ε) L (𝓝 0) := H

lemma energy : Tendsto (fun i => (D i).h) L (𝓝 (binding M)) := by
  have h : startField M 0 = binding M := by simp [startField,binding,mul_assoc]
  rw [← h]
  exact ((start_cont M).tendsto.comp H.small).congr fun i => (D i).start.symm

lemma left : ∀ᶠ i in L, W M ((D i).P.x 0) < 0 := by
  have hs : sideField M 0 < 0 := by
    have he : sideField M 0 = -pairGM M := by simp [sideField,pairGM];ring
    rw [he]
    exact neg_lt_zero.mpr (pairGM_pos M)
  filter_upwards [((side_cont M).tendsto.comp H.small).eventually_lt_const hs] with i hi
  change sideField M ((D i).P.x 0) < 0 at hi
  rw [side_eq M ((D i).fall.inside _ (D i).fall.start)] at hi
  exact neg_of_mul_neg_left hi (sq_nonneg _)

lemma cap : ∀ᶠ i in L,
    Power.Law (D i).motion ∧ (D i).motion.T ≤ timeBound M (binding M) + 1 := by
  have hp := ((time_cont M (binding_pos M)).tendsto.comp H.energy).eventually_lt_const
    (lt_add_one _)
  filter_upwards [H.left,hp] with i hi ht
  exact ⟨(D i).fall.law (D i).response hi,(D i).bound.trans (le_of_lt ht)⟩

lemma small_displacement :
    Tendsto (fun i => (D i).ε * Edge.reach M (D i).h) L (𝓝 0) := by
  have h := H.small.mul ((reach_cont M (binding_pos M)).tendsto.comp H.energy)
  rwa [zero_mul] at h

lemma final_span : Tendsto (fun i => (D i).ε * (D i).endSpan) L (𝓝 1) := by
  have hl := H.small_displacement.const_sub 1
  rw [sub_zero] at hl
  exact hl.squeeze tendsto_const_nhds
    (fun i => (D i).span_low (D i).fall.finish)
    (fun i => (D i).span_high (D i).fall.finish)

/-- Any continuous function of the initial fraction, current fraction and
span ratio converges uniformly on the moving intervals. -/
theorem uniform {f : ℝ × ℝ × ℝ → ℝ} (hc : ContinuousAt f (0,0,1))
    {v : ℝ} (he : f (0,0,1) = v) (hd : 0 < d) :
    ∀ᶠ i in L, ∀ t ∈ Icc 0 (D i).T,
      |f ((D i).ε, (D i).P.x t, normalized (D i).P t) - v| ≤ d := by
  subst v
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hc.tendsto d hd)
  filter_upwards [H.left,H.small.eventually_lt_const hδ,
    H.small_displacement.eventually_lt_const hδ] with i hw hε hq
  intro t ht
  rw [← Real.dist_eq]
  apply le_of_lt
  apply h
  simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,
    abs_of_pos (D i).pos,abs_of_pos ((D i).fall.inside _ ht).1]
  refine ⟨hε,((D i).fall.leftward hw.le ht).trans_lt hε,?_⟩
  have hi := (D i).span_high ht
  have hl := (D i).span_low ht
  rw [abs_lt]
  constructor <;> linarith only [hδ,hi,hl,hq]

end Thin

end ThreeBody.Release.EndGap
