module

public import ThreeBody.FlatChart

/-! # A homeomorphism from the closed shape half-plane with two binary points deleted -/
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
variable {z : ℂ}

lemma source_spec (A : Axes E) (hh : 0 < h) (x : closure (releases E M h)) :
    distances (A.render x.val) = x.val ∧ Hill.positive x.val ∧ Hill.potential M x.val = h := by
  have hd := release_at hh (forward A M hh x)
  rw [forward_source hh] at hd
  have hp := (ordinary_iff _).mp hd.2.1
  have he : Hill.potential M (distances (A.render x.val)) = h := hd.2.2
  rw [hd.1] at hp he
  exact ⟨hd.1,hp,he⟩

lemma source_sides (A : Axes E) (hh : 0 < h) (x : closure (releases E M h)) :
    x.val.1 • sides (ratio x.val) = x.val := by
  have h := source_spec A hh x
  rw [← model_distances A,← Slice.lengths_scale _ h.2.1.1,← render_ratio A h.2.1.1,h.1]

lemma shape_mem (A : Axes E) (hh : 0 < h) (x : closure (releases E M h)) :
    ratio x.val ∈ shapes := by
  have hp := (source_spec A hh x).2.1
  refine ⟨div_nonneg (sqrt_nonneg _) hp.1.le,ordinary_sides.mp ?_⟩
  have hd := scaled_positive hp (inv_pos.mpr hp.1)
  rw [← inv_smul_smul₀ hp.1.ne' (sides (ratio x.val)),source_sides A hh x]
  exact hd

lemma shape_return (A : Axes E) (hh : 0 < h) (x : closure (releases E M h)) :
    Slice.normalize M h (sides (ratio x.val)) = x.val := by
  have hd := source_sides A hh x
  have hp := source_spec A hh x
  have he := scaled_potential M (sides (ratio x.val)) x.val.1
  rw [hd,hp.2.2,eq_div_iff hp.2.1.1.ne'] at he
  rw [Slice.normalize,← he,mul_div_cancel_left₀ _ hh.ne',hd]

lemma to_source (A : Axes E) (M : Masses) (hh : 0 < h) (hz : z ∈ shapes) :
    Slice.normalize M h (sides z) ∈ closure (releases E M h) := by
  have hp := ordinary_sides.mpr hz.2
  have ha := potential_pos M hp
  have hd := div_pos ha hh
  have he := Slice.lengths_scale (bend A 1 z.re z.im) hd
  rw [model_distances] at he
  rw [all_sources A M hh]
  refine ⟨_,(ordinary_iff _).mpr (he.symm ▸ scaled_positive hp hd),?_,he⟩
  change Hill.potential M (distances _) = h
  rw [he,scaled_potential,div_div_cancel₀ ha.ne']

def shapeChart (A : Axes E) (M : Masses) (hh : 0 < h) :
    shapes ≃ₜ closure (releases E M h) where
  toFun z := ⟨_,to_source A M hh z.property⟩
  invFun x := ⟨_,shape_mem A hh x⟩
  left_inv z := Subtype.ext (ratio_scale
    (div_pos (potential_pos M (ordinary_sides.mpr z.property.2)) hh) z.property.1)
  right_inv x := Subtype.ext (shape_return A hh x)
  continuous_toFun := by
    have hs := sides_cont.comp (continuous_subtype_val (p := fun z => z ∈ shapes))
    have ht : Continuous (fun z : shapes => Hill.potential M (sides z.val)) :=
      continuous_iff_continuousAt.mpr fun z =>
        ((potential_cont M (ordinary_sides.mpr z.property.2)).comp sides_cont.continuousAt).comp
          continuous_subtype_val.continuousAt
    exact ((ht.div_const h).smul hs).subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun x : closure (releases E M h) => ratio x.val) :=
      continuous_iff_continuousAt.mpr fun x =>
        (ratio_at (source_spec A hh x).2.1.1).comp continuous_subtype_val.continuousAt
    exact hc.subtype_mk _

end Edge

end ThreeBody.Release
