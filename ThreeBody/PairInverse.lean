module

public import ThreeBody.PairParam

/-! # Starting with a prescribed final spacing -/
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

lemma unitLine_mem (ha : a ∈ Ioo (0:ℝ) 1) : unitLine a ∈ lineSet := by
  have hp := unitLine_positive ha
  exact ⟨unitLine_line _,hp.1.le,hp.2.1.le,hp.2.2.le⟩

/-- The unique boundary record of unit binding for a prescribed final
fraction. The extension outside the open interval only makes the function total. -/
def targeting (A : Axes E) (M : Masses) (a : ℝ) : graph A M 1 :=
  backward A M one_pos ⟨_,last_record A M (unitLine_mem (clipped_mem a))⟩

lemma targeting_finish (A : Axes E) (M : Masses) (a : ℝ) :
    finish (targeting A M a) =
      (gauge A M (unitLine (clipped a)))⁻¹ • unitLine (clipped a) :=
  backward_finish A M one_pos _

lemma targeting_spec (A : Axes E) (M : Masses) (a : ℝ) :
    let x := targeting A M a
    finish x ∈ outline E M 1 ∧ Hill.positive (finish x) ∧
      between .two (finish x) ∧ fraction (finish x) = clipped a := by
  have hp := unitLine_positive (clipped_mem a)
  have hg := gauge_defined A M hp (unitLine_line _)
  dsimp only
  rw [targeting_finish]
  exact ⟨hg.boundary,scaled_positive hp hg.pos,between_scale (unitLine_between _) _,
    (spacing_scale .two _ hg.pos).trans (fraction_unit _)⟩

lemma targeting_source (A : Axes E) (M : Masses) (a : ℝ) :
    between .two (source (targeting A M a)) := by
  have hx := targeting_spec A M a
  have he := hx.1
  rw [outline_eq A M one_pos] at he
  exact (order_kept one_pos _ ((frontier_iff one_pos _).mp he) .two).mpr hx.2.2.1

lemma targeting_pos (A : Axes E) (M : Masses) (a : ℝ) : 0 < fraction (source (targeting A M a)) := by
  obtain ⟨D,hD⟩ := sample_of_record one_pos (targeting A M a) (targeting_spec A M a).2.1
    (targeting_source A M a)
  exact D.pos.trans_eq hD.initial

lemma targeting_small (A : Axes E) (M : Masses) :
    Tendsto (fun a => fraction (source (targeting A M a))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro d hd
  obtain ⟨e,he,hf⟩ := exists_between (lt_min hd zero_lt_one)
  obtain ⟨hed,he₁⟩ := lt_min_iff.mp hf
  let y := starting A M one_pos e
  have hy := arc_result A M one_pos .two (odds e)
  have hp : 0 < fraction (finish y) := (fraction_mem hy.2.1 hy.2.2.2).1
  filter_upwards [Ioo_mem_nhdsGT hp,Ioo_mem_nhdsGT zero_lt_one] with a ha hu
  rw [Real.dist_eq,sub_zero,abs_of_pos (targeting_pos _ _ _)]
  have hx := targeting_spec A M a
  have h₀ : fraction (source y) = e :=
    (starting_source A M one_pos e).2.trans (clipped_eq ⟨he,he₁⟩)
  by_contra! h
  have hb := (boundary_order one_pos y (targeting A M a) hy.1 hx.1 hy.2.2.2 hx.2.2.1).1
    (h₀.trans_lt (hed.trans_le h))
  exact ha.2.not_ge (hb.le.trans ((hx.2.2.2.trans (clipped_eq hu)).le))

theorem inverse_endpoint (A : Axes E) (M : Masses) :
    Endpoint (𝓝[>] (0:ℝ)) M 1 (source ∘ targeting A M)
      (duration ∘ targeting A M) (finish ∘ targeting A M) :=
  endpoint_of_record one_pos (targeting A M) (fun a => (targeting_spec A M a).2.1)
    (targeting_source A M) (targeting_small A M)

end Edge

end ThreeBody.Release
