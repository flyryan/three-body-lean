module

public import ThreeBody.EdgeOrdinary

/-! # A continuous extension of both time and distances to all flat releases -/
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

open Hill

def forward (A : Axes E) (M : Masses) (hh : 0 < h) :
    closure (releases E M h) ≃ₜ graph A M h :=
  ((source_embedding A M hh).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (sources A M hh))).symm

lemma forward_source (hh : 0 < h) (x : closure (releases E M h)) :
    source (forward A M hh x) = x.val :=
  congrArg Subtype.val ((forward A M hh).symm_apply_apply x)

def arrival (A : Axes E) (M : Masses) (hh : 0 < h)
    (x : closure (releases E M h)) : Triple := finish (forward A M hh x)

def waitTime (A : Axes E) (M : Masses) (hh : 0 < h)
    (x : closure (releases E M h)) : ℝ := duration (forward A M hh x)

theorem extension (A : Axes E) (M : Masses) (hh : 0 < h) :
    Continuous (arrival A M hh) ∧ Continuous (waitTime A M hh) ∧
      IsProperMap (arrival A M hh) ∧ range (arrival A M hh) = closure (possible E M h) := by
  let hf := forward A M hh
  refine ⟨(finish_cont A M h).comp hf.continuous,(duration_cont A M h).comp hf.continuous,
    (finish_proper A M hh).comp hf.isProperMap,?_⟩
  exact (hf.surjective.range_comp finish).trans (finishes A M hh)

def embed (X : Domain E M h) : closure (releases E M h) :=
  ⟨X.val,subset_closure ⟨X,rfl⟩⟩

theorem original (A : Axes E) (hh : 0 < h) (X : Domain E M h) :
    arrival A M hh (embed X) = firstMap X ∧
      waitTime A M hh (embed X) = horizon M (A.render X.val) := by
  have he : forward A M hh (embed X) = point A X :=
    old_source hh _ (forward_source hh (embed X))
  rw [arrival,waitTime,he]
  exact ⟨rfl,rfl⟩

theorem limit_record (A : Axes E) (hh : 0 < h) (x : closure (releases E M h))
    {f : ι → Domain E M h} (hf : Tendsto (fun i => (f i).val) L (𝓝 x.val)) :
    Tendsto (fun i => firstMap (f i)) L (𝓝 (arrival A M hh x)) ∧
      Tendsto (fun i => horizon M (A.render (f i).val)) L (𝓝 (waitTime A M hh x)) := by
  have ht : Tendsto (fun i => embed (f i)) L (𝓝 x) := tendsto_subtype_rng.mpr hf
  have hc := extension A M hh
  exact ⟨((hc.1.tendsto x).comp ht).congr (fun i => (original A hh (f i)).1),
    ((hc.2.1.tendsto x).comp ht).congr (fun i => (original A hh (f i)).2)⟩

theorem added_iff (A : Axes E) (hh : 0 < h) (x : closure (releases E M h)) :
    arrival A M hh x ∈ closure (possible E M h) \ possible E M h ↔ lineup (A.render x.val) := by
  rw [arrival,frontier_iff hh,forward_source hh]

theorem clock_prescription (A : Axes E) (hh : 0 < h) (x : closure (releases E M h))
    (hf : M.Represents F) (ht : 0 ≤ t) :
    survives M F (A.render x.val) t ↔ t < waitTime A M hh x := by
  let y := forward A M hh x
  obtain ⟨D⟩ := (realized_limit (s := source y) (T := duration y) (u := finish y) hh y.property).2
  have he := D.lifetime hf ht
  rw [show source y = x.val from forward_source hh x] at he
  exact he

end Edge

end ThreeBody.Release
