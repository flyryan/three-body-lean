module

public import ThreeBody.SpatialEscapeSlopes

/-! # The unique cheapest length also handles both equality cases -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)


lemma strict_right (hr : 0 < R) (ha : optimal M e R ≤ l) (hb : l < L)
    (hn : heavy M*L < R) : threshold M e R l < threshold M e R L := by
  obtain ⟨hp,_,_,h⟩ := choice M e hr
  have hl := hp.trans_le ha
  have hv := strict_cheaper hl.le hb hn
  obtain ⟨hx,hy⟩ := threshold_lower M e R L
  rcases le_or_gt (e + pairProduct M/l) 0 with hs|hs
  · rw [threshold_work hs]
    exact hv.trans_le hx
  rw [threshold_cost hs.le]
  rcases h with hs'|hs'
  · rw [hs'] at ha
    exact (add_lt_add_left (climbs hr ha hb hn) e).trans_le hy
  exact (hs.not_ge ((add_le_add_right (div_le_div_of_nonneg_left (pair_pos M).le hp ha)
    e).trans hs'.le)).elim

lemma strict_left (hr : 0 < R) (hl : 0 < l) (hh : l < L) (hx : L ≤ optimal M e R) :
    threshold M e R L < threshold M e R l := by
  obtain ⟨_,hk,hp,_⟩ := choice M e hr
  rw [threshold_cost (hp.trans (add_le_add_right
    (div_le_div_of_nonneg_left (pair_pos M).le (hl.trans hh) hx) _))]
  exact (add_lt_add_left (declines hr hl hh (hx.trans hk)) e).trans_le (threshold_lower _ _ _ _).2

theorem unique_minimum (hr : 0 < R) (hl : 0 < L) (hn : heavy M*L < R) (e : ℝ) :
    threshold M e R L ≤ threshold M e R (optimal M e R) ↔ L = optimal M e R := by
  rcases lt_trichotomy L (optimal M e R) with hh|hh|hh
  · exact iff_of_false (strict_left hr hl hh le_rfl).not_ge hh.ne
  · rw [hh]
    simp
  exact iff_of_false (strict_right hr le_rfl hh hn).not_ge hh.ne'

theorem border_iff :
    Border M e L f T ↔ innerRadius (f T) < L ∧ heavy M*L < rho M f T ∧
      0 < radialSpeed M f T ∧ threshold M e (rho M f T) L ≤ outerMass M*(radialSpeed M f T)^2/2 := by
  rw [threshold,←le_sub_iff_add_le',max_le_iff]
  have he : outerMass M*(radialSpeed M f T)^2/2-scale M * potential M (rho M f T) L =
      outerMass M*score M L f T/2 := by
    unfold scale score spare
    ring
  rw [he,le_div_iff₀ two_pos,zero_mul,←mul_zero (outerMass M),mul_le_mul_iff_right₀ (outer_pos M),mul_zero]
  exact ⟨fun i => ⟨i.inside,i.outside,i.out,i.fast,i.binding⟩,
    fun ⟨hi,ho,hv,hf,hb⟩ => ⟨hi,ho,hv,hf,hb⟩⟩

theorem Border.best (i : Border M e L f T) (ht : Physical M e f T) :
    Border M e (optimal M e (rho M f T)) f T := by
  have hR : 0 < rho M f T := i.band.radius
  obtain ⟨h₁,h₂⟩ := admissible M e hR
  obtain ⟨hi,ho,hu,hv⟩ := border_iff.mp i
  have hg := (minimizes hR ((norm_nonneg _).trans_lt hi) ho e).trans hv
  refine border_iff.mpr ⟨?_,h₂,hu,hg⟩
  by_contra! hx
  have hl := h₁.trans_le hx
  have hn := (mul_le_mul_of_nonneg_left hi.le (heavy_pos M).le).trans_lt ho
  have hw : Band M (innerRadius (f T)) (f T) := ⟨le_rfl,hn⟩
  have hh := (strict_right hR hx hi ho).trans_le hv
  have hc := (threshold_lower _ _ _ _).2.trans_lt hh
  unfold cost scale at hc
  have hb : e + pairProduct M / innerRadius (f T) <
      outerMass M * score M (innerRadius (f T)) f T / 2 := by
    unfold score spare
    linarith only [hc]
  exact (hw.cannot_reach ht hl hb).false

/-- One length also decides all the tests with equality allowed. -/
theorem best_inclusive (ht : Physical M e f T) :
    Border M e (optimal M e (rho M f T)) f T ↔ ∃ L, Border M e L f T :=
  ⟨fun i => ⟨_,i⟩,fun ⟨_,i⟩ => i.best ht⟩

end Tidal.Endpoint

end ThreeBody.Space
