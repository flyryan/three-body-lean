module

public import ThreeBody.EdgeGraph
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Compactness of all records over bounded sets at either end -/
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

def source (x : graph A M h) := x.val.1
def finish (x : graph A M h) := x.val.2.2
def duration (x : graph A M h) := x.val.2.1

lemma source_cont (A : Axes E) (M : Masses) (h : ℝ) :
    Continuous (source : graph A M h → _) := continuous_subtype_val.fst

lemma finish_cont (A : Axes E) (M : Masses) (h : ℝ) :
    Continuous (finish : graph A M h → _) := continuous_subtype_val.snd.snd

lemma duration_cont (A : Axes E) (M : Masses) (h : ℝ) :
    Continuous (duration : graph A M h → _) := continuous_subtype_val.snd.fst

def reach (M : Masses) (h : ℝ) := √(timeBound M h * lengthCost M h)

theorem extent (hh : 0 < h) (x : graph A M h) :
    ‖duration x‖ ≤ timeBound M h ∧ dist (source x) (finish x) ≤ reach M h := by
  obtain ⟨he,⟨D⟩⟩ := realized_limit (T := duration x) (s := source x) (u := finish x) hh x.property
  have ht : duration x ≤ timeBound M h := by
    apply le_of_tendsto D.stop
    filter_upwards with i
    have hl := (D.motion i).toContact.time_lt
    rw [D.level] at hl
    exact hl.le
  refine ⟨by rwa [Real.norm_of_nonneg D.positive.le],?_⟩
  have hi := distances_cont.continuousAt.tendsto.comp D.start
  rw [he] at hi
  rw [reach,Real.le_sqrt dist_nonneg (mul_nonneg (timeBound_pos M hh).le (lengthCost_pos M hh).le)]
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (lengthCost_pos M hh).le)
  apply le_of_tendsto_of_tendsto ((hi.dist D.arrival).pow 2) (D.stop.mul_const (lengthCost M h))
  filter_upwards with i
  simpa only [sub_zero] using! (D.motion i).toContact.final_lengths hh (D.level i)
    (left_mem_Icc.mpr (D.motion i).time.le)

lemma proper_by_bound {f : graph A M h → Triple} (hf : Continuous f) (c : ℝ)
    (hb : ∀ x, ‖x.val‖ ≤ max (timeBound M h) (c+‖f x‖)) : IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf,?_⟩
  intro K hk
  obtain ⟨b,hs⟩ := hk.isBounded.exists_norm_le
  have hg : IsClosed (graph A M h) := isClosed_closure
  have hc := hg.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0:Entry) (max (timeBound M h) (c+b)))
  refine hc.of_isClosed_subset (hk.isClosed.preimage hf) ?_
  intro x hx
  change x.val ∈ closedBall (0:Entry) _
  rw [mem_closedBall,dist_eq_norm,sub_zero]
  exact (hb x).trans (max_le_max le_rfl (add_le_add_right (hs _ hx) _))

theorem source_proper (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsProperMap (source : graph A M h → Triple) := by
  apply proper_by_bound (source_cont A M h) (reach M h)
  intro x
  obtain ⟨ht,hd⟩ := extent hh x
  rw [dist_comm,dist_eq_norm] at hd
  rw [Prod.norm_def,Prod.norm_def]
  have hl : ‖finish x‖ ≤ reach M h+‖source x‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left hd _)
  exact max_le ((le_add_of_nonneg_left (sqrt_nonneg _)).trans (le_max_right _ _))
    (max_le (ht.trans (le_max_left _ _)) (hl.trans (le_max_right _ _)))

theorem finish_proper (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsProperMap (finish : graph A M h → Triple) := by
  apply proper_by_bound (finish_cont A M h) (reach M h)
  intro x
  obtain ⟨ht,hd⟩ := extent hh x
  rw [dist_eq_norm] at hd
  rw [Prod.norm_def,Prod.norm_def]
  have hl : ‖source x‖ ≤ reach M h+‖finish x‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left hd _)
  exact max_le (hl.trans (le_max_right _ _))
    (max_le (ht.trans (le_max_left _ _))
      ((le_add_of_nonneg_left (sqrt_nonneg _)).trans (le_max_right _ _)))

end Edge

end ThreeBody.Release
