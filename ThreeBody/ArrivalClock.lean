module

public import ThreeBody.GaugeRange

/-! # The arrival time as a function of a limiting record -/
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

open Slice Hill
variable {C : Axes E}

def backward (A : Axes E) (M : Masses) (hh : 0 < h) :
    closure (possible E M h) ≃ₜ graph A M h :=
  ((finish_embedding A M hh).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (finishes A M hh))).symm

lemma backward_finish (A : Axes E) (M : Masses) (hh : 0 < h) (s : closure (possible E M h)) :
    finish (backward A M hh s) = s.val :=
  congrArg Subtype.val ((backward A M hh).symm_apply_apply s)

/-- Outside the closed range the value is a placeholder. -/
def elapsed (A : Axes E) (M : Masses) (hh : 0 < h) (s : Triple) : ℝ := by
  classical
  exact if hs : s ∈ closure (possible E M h) then duration (backward A M hh ⟨s,hs⟩) else 0

lemma elapsed_spec (A : Axes E) (M : Masses) (hh : 0 < h) (hs : s ∈ closure (possible E M h)) :
    elapsed A M hh s = duration (backward A M hh ⟨s,hs⟩) := by
  rw [elapsed,dite_eq_left hs]

theorem elapsed_cont (A : Axes E) (M : Masses) (hh : 0 < h) :
    ContinuousOn (elapsed A M hh) (closure (possible E M h)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((duration_cont _ _ _).comp (backward A M hh).continuous).congr
  exact fun x => (elapsed_spec A M hh x.property).symm

theorem elapsed_eq (hh : 0 < h) (x : graph A M h) (he : finish x = s) :
    elapsed A M hh s = duration x := by
  have hm : s ∈ closure (possible E M h) := by rw [← finishes A M hh];exact ⟨x,he⟩
  rw [elapsed_spec A M hh hm]
  exact congrArg duration ((finish_embedding A M hh).injective
    ((backward_finish A M hh ⟨s,hm⟩).trans he.symm))

lemma elapsed_bounds (A : Axes E) (M : Masses) (hh : 0 < h)
    (hs : s ∈ closure (possible E M h)) :
    0 < elapsed A M hh s ∧ elapsed A M hh s ≤ timeBound M h := by
  rw [← finishes A M hh] at hs
  obtain ⟨x,rfl⟩ := hs
  rw [elapsed_eq hh x rfl]
  obtain ⟨_,⟨D⟩⟩ := realized_limit (T := duration x) (s := source x) (u := finish x) hh x.property
  exact ⟨D.positive,(le_abs_self _).trans (extent hh x).1⟩

theorem elapsed_scale (A C : Axes E) (M : Masses) (hh : 0 < h) (hk : 0 < k)
    (hs : s ∈ closure (possible E M h)) :
    elapsed C M (mul_pos hk hh) (k⁻¹ • s) = elapsed A M hh s / factor k := by
  rw [← finishes A M hh] at hs
  obtain ⟨x,rfl⟩ := hs
  rw [elapsed_eq hh x rfl]
  exact elapsed_eq _ ⟨_,resize_graph C hk x⟩ rfl

theorem elapsed_order (A C : Axes E) (hh : 0 < h) (hk : 0 < k)
    (hs : s ∈ closure (possible E M h)) (hu : s ∈ closure (possible E M k))
    (hp : Hill.positive s) (he : h < k) : elapsed C M hk s < elapsed A M hh s := by
  rw [← finishes A M hh] at hs
  rw [← finishes C M hk] at hu
  obtain ⟨x,rfl⟩ := hs
  obtain ⟨y,hy⟩ := hu
  rw [elapsed_eq hh x rfl,elapsed_eq hk y hy]
  have hv := ordinary_history hk hh y x (hy.symm ▸ hp) hy
  exact lt_of_not_ge fun h => h.eq_or_lt.elim
    (fun e => he.ne' (hv.2 e).2) (fun hl => he.not_gt (hv.1 hl))

end Edge

end ThreeBody.Release
