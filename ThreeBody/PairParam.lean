module

public import ThreeBody.PairReading

/-! # Parameterizing the limiting record by its initial spacing -/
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

open EndGap Hill Slice

/-- Unit span, with body two between one and three. -/
def unitLine (a : ℝ) : Triple := (a,1-a,1)

lemma unitLine_between (a : ℝ) : between .two (unitLine a) := by
  change a + (1-a) = 1
  ring

lemma unitLine_line (a : ℝ) : OnLine (unitLine a) := Or.inl (unitLine_between a)

lemma unitLine_positive (ha : a ∈ Ioo (0:ℝ) 1) : Hill.positive (unitLine a) :=
  ⟨ha.1,sub_pos.mpr ha.2,one_pos⟩

lemma fraction_unit (a : ℝ) : fraction (unitLine a) = a := div_one a

lemma fraction_mem (hs : Hill.positive s) (hb : between .two s) :
    fraction s ∈ Ioo (0:ℝ) 1 := by
  refine ⟨div_pos hs.1 hs.2.2,(div_lt_one hs.2.2).mpr ?_⟩
  exact (lt_add_of_pos_right _ hs.2.1).trans_eq hb

/-- Outside the open interval the parameter is set to the midpoint. -/
def clipped (a : ℝ) : ℝ := if 0 < a ∧ a < 1 then a else 1/2

lemma clipped_mem (a : ℝ) : clipped a ∈ Ioo (0:ℝ) 1 := by
  unfold clipped
  split
  · exact ‹0 < a ∧ a < 1›
  norm_num

lemma clipped_eq (ha : a ∈ Ioo (0:ℝ) 1) : clipped a = a := ite_eq_left ha

def odds (a : ℝ) : interval .two :=
  ⟨(1-clipped a)/clipped a,div_pos (sub_pos.mpr (clipped_mem a).2) (clipped_mem a).1⟩

def starting (A : Axes E) (M : Masses) (hh : 0 < h) (a : ℝ) :=
  forward A M hh (shapeChart A M hh (edgePoint .two (odds a)))

lemma starting_finish (A : Axes E) (M : Masses) (hh : 0 < h) (a : ℝ) :
    finish (starting A M hh a) = arc A M hh .two (odds a) := rfl

lemma starting_source (A : Axes E) (M : Masses) (hh : 0 < h) (a : ℝ) :
    let x := starting A M hh a
    between .two (source x) ∧ fraction (source x) = clipped a := by
  let z := edgePoint .two (odds a)
  let k := Hill.potential M (sides z.val) / h
  have hk : 0 < k := div_pos (potential_pos M (ordinary_sides.mpr z.property.2)) hh
  have he : source (starting A M hh a) = k • sides z.val :=
    forward_source hh (shapeChart A M hh z)
  have hp : 0 < (odds a).val := (odds a).property
  have hf : fraction (sides z.val) = clipped a := by
    change (1:ℝ) / ‖1 + ((odds a).val : ℂ)‖ = clipped a
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (add_pos one_pos hp)]
    have hc := (clipped_mem a).1
    change 1 / (1 + (1-clipped a)/clipped a) = clipped a
    rw [show 1 + (1-clipped a)/clipped a = 1 / clipped a by field_simp;ring]
    field_simp
  have hb : between .two (sides z.val) :=
    ((real_side ((real_mem _).mp z.property) .two).mpr (odds a).property)
  dsimp only
  rw [he]
  exact ⟨between_scale hb _,(spacing_scale .two _ hk).trans hf⟩

theorem endpoint (A : Axes E) (M : Masses) (hh : 0 < h) :
    Endpoint (𝓝[>] (0:ℝ)) M h (source ∘ starting A M hh)
      (duration ∘ starting A M hh) (finish ∘ starting A M hh) := by
  apply endpoint_of_record hh
  · exact fun a => (arc_result A M hh .two (odds a)).2.1
  · exact fun a => (starting_source A M hh a).1
  apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  exact ((starting_source A M hh a).2.trans (clipped_eq ha)).symm

end Edge

end ThreeBody.Release
