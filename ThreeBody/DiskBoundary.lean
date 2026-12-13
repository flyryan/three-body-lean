module

public import ThreeBody.ShapeDisk

/-! # The three punctures and the exact relative boundary of the first-lineup image -/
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

lemma source_line (A : Axes E) (hh : 0 < h) (x : closure (releases E M h)) :
    lineup (A.render x.val) ↔ (ratio x.val).im = 0 := by
  have ha := (source_spec A hh x).2.1.1
  change lineup (bend A x.val.1 (along x.val) (across x.val)) ↔ across x.val/x.val.1 = 0
  rw [div_eq_zero_iff,or_iff_left ha.ne']
  constructor
  · intro hl
    by_contra hn
    have hp := lt_of_le_of_ne (show 0 ≤ across x.val from sqrt_nonneg _) (Ne.symm hn)
    exact (line_iff _).mp hl (bend_triangle A ha.ne' _ hp)
  intro he
  rw [he]
  exact ⟨A.u,x.val.1,along x.val,by simp [bend,leftGap],by simp [bend,rightGap]⟩

def byShape (A : Axes E) (M : Masses) (hh : 0 < h) (z : shapes) :=
  arrival A M hh (shapeChart A M hh z)

theorem byShape_closed (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsClosedEmbedding (byShape A M hh) :=
  (proper_embedding A M hh).comp (shapeChart A M hh).isClosedEmbedding

theorem byShape_outline (A : Axes E) (M : Masses) (hh : 0 < h) (z : shapes) :
    byShape A M hh z ∈ outline E M h ↔ z.val.im = 0 := by
  rw [byShape,frontier_release,source_line A hh]
  exact iff_of_eq (congrArg (fun w : shapes => w.val.im = 0)
    ((shapeChart A M hh).symm_apply_apply z))

theorem shape_range (A : Axes E) (M : Masses) (hh : 0 < h) :
    range (byShape A M hh) = closure (possible E M h) :=
  ((shapeChart A M hh).surjective.range_comp (arrival A M hh)).trans (extension A M hh).2.2.2

def byDisk (A : Axes E) (M : Masses) (hh : 0 < h) : disk → Triple :=
  byShape A M hh ∘ diskChart.symm

/-- Relative to the plane of lineups the entire frontier is the surviving
part of the circle. No finite points at infinity have to be added. -/
theorem disk_boundary (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsClosedEmbedding (byDisk A M hh) ∧ IsProperMap (byDisk A M hh) ∧
      range (byDisk A M hh) = closure (possible E M h) ∧
      ∀ w : disk, (byDisk A M hh w ∈ outline E M h ↔ ‖w.val‖ = 1) ∧
        (byDisk A M hh w ∈ possible E M h ↔ ‖w.val‖ < 1) := by
  have he := (byShape_closed A M hh).comp diskChart.symm.isClosedEmbedding
  have hr : range (byDisk A M hh) = closure (possible E M h) :=
    (diskChart.symm.surjective.range_comp (byShape A M hh)).trans (shape_range A M hh)
  refine ⟨he,he.isProperMap,hr,fun w => ?_⟩
  have hc : byDisk A M hh w ∈ outline E M h ↔ ‖w.val‖ = 1 := by
    have hn : circle (diskChart.symm w).val = w.val :=
      congrArg Subtype.val (diskChart.apply_symm_apply w)
    rw [byDisk,Function.comp_apply,byShape_outline,← circle_unit (diskChart.symm w).property.1,hn]
  refine ⟨hc,?_⟩
  have hmem : byDisk A M hh w ∈ closure (possible E M h) := hr ▸ mem_range_self w
  rw [outline_eq A M hh,Set.mem_sdiff,and_iff_right hmem] at hc
  rw [lt_iff_le_and_ne,and_iff_right w.property.1,ne_eq,← hc,not_not]

end Edge

end ThreeBody.Release
