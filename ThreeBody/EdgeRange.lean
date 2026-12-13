module

public import ThreeBody.EdgeProper
public import ThreeBody.UniformExclusion

/-! # Both closed projections and their domains of ordinary and singular records -/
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

def releases (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Masses) (h : ℝ) : Set Triple := range (fun X : Domain E M h => X.val)

lemma im_limit (f : Entry → Triple) (hc : Continuous f)
    (hp : IsProperMap (fun x : graph A M h => f x.val)) :
    range (fun x : graph A M h => f x.val) =
      closure (range (fun X : Domain E M h => f (entry A X))) := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg⟩ := sequence_of x.property
    exact isClosed_closure.mem_of_tendsto (hc.continuousAt.tendsto.comp hg)
      (Eventually.of_forall (fun n => subset_closure ⟨g n,rfl⟩))
  apply closure_minimal _ hp.isClosedMap.isClosed_range
  rintro _ ⟨X,rfl⟩
  exact ⟨⟨_,entry_mem A X⟩,rfl⟩

theorem sources (A : Axes E) (M : Masses) (hh : 0 < h) :
    range (source : graph A M h → Triple) = closure (releases E M h) :=
  im_limit Prod.fst continuous_fst (source_proper A M hh)

theorem finishes (A : Axes E) (M : Masses) (hh : 0 < h) :
    range (finish : graph A M h → Triple) = closure (possible E M h) :=
  im_limit (fun x => x.2.2) continuous_snd.snd (finish_proper A M hh)

theorem source_embedding (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsClosedEmbedding (source : graph A M h → Triple) := by
  refine .of_continuous_injective_isClosedMap (source_cont A M h) ?_
    (source_proper A M hh).isClosedMap
  rintro ⟨⟨s,T,u⟩,hx⟩ ⟨⟨z,S,y⟩,hy⟩ (he : s = z)
  subst z
  obtain ⟨rfl,rfl⟩ := single_valued hh hx hy
  rfl

lemma target_closed : IsClosed lineSet := by
  have he : lineSet = {s | decode (code s) = s} :=
    Set.ext fun s => ⟨decode_code,fun h => (show decode (code s) = s from h) ▸ decode_mem (code s)⟩
  rw [he]
  exact isClosed_eq (decode_cont.comp code_cont) continuous_id

theorem final_line (x : graph A M h) : finish x ∈ lineSet := by
  obtain ⟨g,hg⟩ := sequence_of x.property
  exact target_closed.mem_of_tendsto hg.snd_nhds.snd_nhds
    (Eventually.of_forall fun n => (lineMap (g n)).property)

theorem above_energy (hh : 0 < h) (x : graph A M h) (hp : Hill.positive (finish x)) :
    h < Hill.potential M (finish x) := by
  apply strictly_inside (E := E) hh hp
  rw [← finishes A M hh]
  exact mem_range_self x

theorem release_at (hh : 0 < h) (x : graph A M h) :
    distances (A.render (source x)) = source x ∧ Sundman.ordinary (A.render (source x)) ∧
      M.binding (A.render (source x)) = h := by
  obtain ⟨he,⟨D⟩⟩ := realized_limit (T := duration x) (s := source x) (u := finish x) hh x.property
  exact ⟨he,D.ordinary_start⟩

lemma ordinary_input (hh : 0 < h) (x : graph A M h)
    (hg : triangle (A.render (source x))) : source x ∈ releases E M h :=
  ⟨⟨_,_,hg,(release_at hh x).2.2,(release_at hh x).1⟩,rfl⟩

end Edge

end ThreeBody.Release
