module

public import ThreeBody.PhasePool
public import ThreeBody.CompactEnd
public import ThreeBody.PressurePole

/-! # Uniformly regular prefixes for limits of released triangles -/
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

open Sundman

/-- A converging family of complete first falls. Only the initial position,
the clock and the final distances are prescribed to converge. -/
structure Approach (M : Masses) (h : ℝ) (Q : Bodies E) (T : ℝ) (s : Triple)
    {ι : Type*} (L : Filter ι) where
  hh : 0 < h
  time : ι → ℝ
  q : ι → ℝ → Bodies E
  v : ι → ℝ → Bodies E
  motion : ∀ i, FirstContact M (time i) (q i) (v i)
  level : ∀ i, M.binding (q i 0) = h
  start : Tendsto (fun i => q i 0) L (𝓝 Q)
  stop : Tendsto time L (𝓝 T)
  arrival : Tendsto (fun i => distances (q i (time i))) L (𝓝 s)

namespace Approach
variable [L.NeBot] (D : Approach M h Q T s L)

include D in
lemma positive : 0 < T := by
  apply (minimumTime_pos M D.hh).trans_le
  exact ge_of_tendsto D.stop (Eventually.of_forall fun i =>
    (D.motion i).toContact.time_floor (D.motion i).line D.hh (D.level i))

include D in
lemma ordinary_start : ordinary Q ∧ M.binding Q = h := by
  have hd := distances_cont.continuousAt.tendsto.comp D.start
  have hg : SeparatedBy (gapBound M h) (distances Q) := by
    have hi (i) := gaps_by_binding ((D.motion i).rank _ (left_mem_Ico.mpr (D.motion i).time))
      D.hh (D.level i).le
    exact ⟨ge_of_tendsto hd.fst_nhds (Eventually.of_forall fun i => (hi i).1),
      ge_of_tendsto hd.snd_nhds.fst_nhds (Eventually.of_forall fun i => (hi i).2.1),
      ge_of_tendsto hd.snd_nhds.snd_nhds (Eventually.of_forall fun i => (hi i).2.2)⟩
  have ha := gapBound_pos M D.hh
  have ho : Hill.positive (distances Q) :=
    ⟨ha.trans_le hg.1,ha.trans_le hg.2.1,ha.trans_le hg.2.2⟩
  refine ⟨?_,tendsto_nhds_unique ((Hill.potential_cont M ho).tendsto.comp hd)
    (tendsto_const_nhds.congr (fun i => (D.level i).symm))⟩
  unfold ordinary Gaps.regular
  rw [gap_sum]
  exact ho

def path (F : Gaps) (i : ι) := record M F (D.q i) (D.v i)

omit [L.NeBot] in
lemma before_end (hf : M.Represents F) (ht : t < T) :
    ∀ᶠ i in L, FlowPiece (joint M F) safe t (D.path F i) := by
  filter_upwards [D.stop.eventually (lt_mem_nhds ht)] with i hi
  exact (recorded (D.motion i).toContact hf).prefix hi

omit [L.NeBot] in
lemma source_limit (F : Gaps) : Tendsto (fun i => D.path F i 0) L (𝓝 (origin Q)) := by
  apply (origin_cont.continuousAt.tendsto.comp D.start).congr
  exact fun i => (record_zero (D.motion i).toContact F).symm

omit [L.NeBot] in
lemma compact_prefix [ProperSpace E] (hf : M.Represents F) (ht : t ∈ Ico 0 T) :
    ∃ K : Set (Bundle E), IsCompact K ∧ (∀ a ∈ K, safe a) ∧
      ∀ r ∈ Icc 0 t, ∀ᶠ i in L, D.path F i r ∈ K := by
  let e := (T-t)/2
  have he : 0 < e := half_pos (sub_pos.mpr ht.2)
  let b := ‖Q‖+1
  let d := ‖distances Q‖+1
  let δ := earlyGap M h d e
  have hδ : 0 < δ := earlyGap_pos M D.hh d e
  refine ⟨safeSet E δ (stateCap M h b δ) ×ˢ closedBall 0 (1/e),
    (safe_compact _ _).prod (isCompact_closedBall _ _),fun _ hy => safe_regular hδ hy.1,?_⟩
  intro r hr
  have hx : t+e < T := by dsimp [e];linarith only [ht.2]
  filter_upwards [D.stop.eventually (lt_mem_nhds hx),
    D.start.norm.eventually (gt_mem_nhds (lt_add_one _)),
    (distances_cont.continuousAt.tendsto.comp D.start).norm.eventually
      (gt_mem_nhds (lt_add_one _))] with i hi hq hd
  have ha : r ≤ D.time i-e := by linarith only [hi,hr.2]
  have H := (D.motion i).toContact
  have hc : r ∈ Ico 0 (D.time i) := ⟨hr.1,ha.trans_lt (sub_lt_self _ he)⟩
  have hg := H.separated D.hh (D.level i) hd.le he hr.1 ha
  constructor
  · rw [path,record_at _ _ _ _ hr.1]
    exact in_pool H D.hh (D.level i) hq.le hc hδ hg
  rw [mem_closedBall,dist_eq_norm,sub_zero]
  exact tensor_bound H hf he hr.1 ha

end Approach

end Edge

end ThreeBody.Release
