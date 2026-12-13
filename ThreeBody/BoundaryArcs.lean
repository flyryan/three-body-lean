module

public import ThreeBody.ShapeEdges

/-! # The exact frontier consists of three proper arcs, one for each middle label -/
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
variable {i j : Middle}

def arc (A : Axes E) (M : Masses) (hh : 0 < h) (j : Middle) : interval j → Triple :=
  byShape A M hh ∘ edgePoint j

theorem arc_embedding (A : Axes E) (M : Masses) (hh : 0 < h) (j : Middle) :
    IsClosedEmbedding (arc A M hh j) ∧ IsProperMap (arc A M hh j) := by
  have h := (byShape_closed A M hh).comp (edge_embedding j)
  exact ⟨h,h.isProperMap⟩

theorem arc_result (A : Axes E) (M : Masses) (hh : 0 < h) (j : Middle) (r : interval j) :
    let s := arc A M hh j r
    s ∈ outline E M h ∧ Hill.positive s ∧ h < Hill.potential M s ∧ between j s := by
  let z := edgePoint j r
  let x := shapeChart A M hh z
  let y := forward A M hh x
  have hz : z ∈ range (edgePoint j) := mem_range_self r
  rw [edge_range] at hz
  have ht := (byShape_outline A M hh z).mpr hz.1
  have hf : finish y ∈ closure (possible E M h) \ possible E M h := by
    rw [← outline_eq A M hh]
    exact ht
  have hl := (frontier_iff hh y).mp hf
  obtain ⟨ha,hb⟩ := added_ordinary hh y (fun h => hf.2 ((interior_iff hh y).mpr h))
  refine ⟨ht,ha,hb,(order_kept hh y hl j).mp ?_⟩
  rw [show source y = x.val from forward_source hh x]
  change between j ((Hill.potential M (sides z.val)/h) • sides z.val)
  have he := hz.2
  cases j <;> simp only [between,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_add] at he ⊢ <;>
    rw [he]

theorem three_arcs (A : Axes E) (M : Masses) (hh : 0 < h) :
    outline E M h = ⋃ j, range (arc A M hh j) := by
  ext s
  rw [mem_iUnion]
  constructor
  · intro hs
    have hw := hs
    rw [outline_eq A M hh] at hw
    have ht := hw.1
    rw [← shape_range A M hh] at ht
    obtain ⟨z,rfl⟩ := ht
    obtain ⟨j,r,hj⟩ := covers ((byShape_outline A M hh z).mp hs)
    exact ⟨j,r,congrArg (byShape A M hh) hj⟩
  rintro ⟨j,r,rfl⟩
  exact (arc_result A M hh j r).1

theorem disjoint_arcs (A : Axes E) (M : Masses) (hh : 0 < h) (hi : i ≠ j) :
    Disjoint (range (arc A M hh i)) (range (arc A M hh j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨r,rfl⟩ ⟨u,he⟩
  have hr := arc_result A M hh i r
  exact hi (middle_unique hr.2.1 hr.2.2.2 (he ▸ (arc_result A M hh j u).2.2.2))

theorem on_arc (A : Axes E) (M : Masses) (hh : 0 < h) (j : Middle) (s : Triple) :
    s ∈ range (arc A M hh j) ↔ s ∈ outline E M h ∧ between j s := by
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨(arc_result A M hh j r).1,(arc_result A M hh j r).2.2.2⟩
  rintro ⟨hs,hb⟩
  rw [three_arcs A M hh,mem_iUnion] at hs
  obtain ⟨i,r,rfl⟩ := hs
  have hr := arc_result A M hh i r
  rw [← middle_unique hr.2.1 hr.2.2.2 hb]
  exact mem_range_self r

end Edge

end ThreeBody.Release
