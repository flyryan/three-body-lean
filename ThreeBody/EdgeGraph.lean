module

public import ThreeBody.EdgeReading

/-! # The closed graph of release distances, first contact time and final distances -/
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

abbrev Entry := Triple × ℝ × Triple

def entry (A : Axes E) (X : Domain E M h) : Entry :=
  (X.val,horizon M (A.render X.val),firstMap X)

def graph (A : Axes E) (M : Masses) (h : ℝ) : Set Entry :=
  closure (range (entry A (M := M) (h := h)))

theorem entry_mem (A : Axes E) (X : Domain E M h) : entry A X ∈ graph A M h :=
  subset_closure (mem_range_self X)

theorem sequence_of {x : Entry} (hx : x ∈ graph A M h) :
    ∃ f : ℕ → Domain E M h, Tendsto (fun n => entry A (f n)) atTop (𝓝 x) := by
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose f hf using hg
  refine ⟨f,ht.congr ?_⟩
  exact fun n => (hf n).symm

omit [ProperSpace E] in
lemma render_at (A : Axes E) (hs : 0 < s.1) : ContinuousAt A.render s := by
  have hp : 2*s.1 ≠ 0 := (mul_pos (by norm_num) hs).ne'
  have hc : ContinuousAt along s := by
    unfold along
    apply ContinuousAt.div <;> first | exact hp | fun_prop
  unfold Axes.render across
  fun_prop

lemma full_start (hh : 0 < h) (hx : (s,T,u) ∈ graph A M h) :
    SeparatedBy (gapBound M h) s := by
  obtain ⟨f,hf⟩ := sequence_of hx
  have hg (n) : SeparatedBy (gapBound M h) (f n).val := by
    obtain ⟨Q,hq,hb,he⟩ := (f n).property
    rw [← he]
    exact gaps_by_binding hq hh hb.le
  have he : Tendsto (fun n => (f n).val) atTop (𝓝 s) := hf.fst_nhds
  exact ⟨ge_of_tendsto he.fst_nhds (Eventually.of_forall fun n => (hg n).1),
    ge_of_tendsto he.snd_nhds.fst_nhds (Eventually.of_forall fun n => (hg n).2.1),
    ge_of_tendsto he.snd_nhds.snd_nhds (Eventually.of_forall fun n => (hg n).2.2)⟩

theorem realized_limit (hh : 0 < h) (hx : (s,T,u) ∈ graph A M h) :
    distances (A.render s) = s ∧ Nonempty (Approach M h (A.render s) T u (atTop : Filter ℕ)) := by
  obtain ⟨f,hf⟩ := sequence_of hx
  have hc := render_at A ((gapBound_pos M hh).trans_le (full_start hh hx).1)
  have ht : Tendsto (fun n => (f n).val) atTop (𝓝 s) := hf.fst_nhds
  have hm := hc.tendsto.comp ht
  choose q v hq H using fun n => first_contact M (Slice.rank (f n) A).1
  have hb (n) : M.binding (q n 0) = h := by rw [hq n];exact (Slice.rank (f n) A).2.1
  have hd (n) : distances (q n 0) = (f n).val := by rw [hq n];exact (Slice.rank (f n) A).2.2
  have hi : Tendsto (fun n => q n 0) atTop (𝓝 (A.render s)) :=
    hm.congr (fun n => (hq n).symm)
  refine ⟨tendsto_nhds_unique (distances_cont.continuousAt.tendsto.comp hi)
    (ht.congr (fun n => (hd n).symm)),
    ⟨⟨hh,_,q,v,H,hb,hi,hf.snd_nhds.fst_nhds,?_⟩⟩⟩
  apply hf.snd_nhds.snd_nhds.congr
  intro n
  exact (firstMap_iff _ _).mpr ⟨_,_,_,H n,hb n,hd n,rfl⟩

/-- No dependence on how an initially flat triangle is approached. -/
theorem single_valued {y : Triple} (hh : 0 < h)
    (hx : (s,T,u) ∈ graph A M h) (hy : (s,S,y) ∈ graph A M h) : T = S ∧ u = y := by
  obtain ⟨D⟩ := (realized_limit hh hx).2
  obtain ⟨G⟩ := (realized_limit hh hy).2
  exact D.same_record G

end Edge

end ThreeBody.Release
