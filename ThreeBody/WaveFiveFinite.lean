module

public import ThreeBody.WaveFiveRobust
public import ThreeBody.SpatialTubeSafe

/-! # Any allowed rounding rule obeys the same finite probability bounds -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Reduce.Five
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
variable {p q k l r t : ℝ} {n : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
open Slow.Tube
variable {u v : ℝ → ℝ} {A B : Set ℝ}

/-- The functions may depend on the nominal sideways launch k.
An unrounded launch has u constant and v the identity. -/
def Allowed (p : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ k ∈ rightInterval, 1 ≤ u k ∧ u k ≤ 1+3/10^10 ∧
    |u k-p| ≤ 3/10^17 ∧ |v k-k| ≤ 1/10^18

def success (u v : ℝ → ℝ) : Set ℝ :=
  {k ∈ rightInterval | v k ∈ close (fun _ => u k) (1/10^34)}

lemma Split.inside (h : Split p A B) (he : Allowed p u v) : A ⊆ success u v := by
  intro k hk
  have hk' := h.near hk
  obtain ⟨hq,hu,hs,hk''⟩ := he k hk'
  obtain ⟨⟨D,f,hf⟩,h₁⟩ := h.smaller k hk _ _ hq hu hs hk''
  obtain ⟨ht,hm⟩ := h₁ D f hf
  obtain ⟨t,hh⟩ := ht.attained
  obtain ⟨τ,hh',_,_⟩ := ht.passes
  refine ⟨hk',?_,D,f,hf,t,hh.1,(hh'.motion t hh.1).1,hh.2.trans_lt hm⟩
  rw [rightInterval,mem_Icc] at hk'
  rw [abs_le] at hk''
  rw [abs_le]
  constructor <;> linarith

lemma Split.outside (h : Split p A B) (he : Allowed p u v) : success u v ⊆ rightInterval \ B := by
  rintro k ⟨hk,_,D,f,hf,t,ht,_,ht'⟩
  refine ⟨hk,fun hb => ?_⟩
  obtain ⟨hq,hu,hs,hk''⟩ := he k hk
  have hh := ((h.larger k hb _ _ hq hu hs hk'').2 D f hf).2
  exact (le_time f ht).not_gt (ht'.trans hh)

lemma Split.range (h : Split p A B) (he : Allowed p u v) :
    7106/10^7 ≤ volume.real (success u v) / volume.real rightInterval ∧
    volume.real (success u v) / volume.real rightInterval < 1/1000 := by
  have hi : volume rightInterval ≠ ⊤ := measure_Icc_lt_top.ne
  have hf : volume (rightInterval \ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hi (measure_mono sdiff_subset)
  have hs : volume (success u v) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (measure_mono (h.outside he))
  constructor
  · rw [←h.sizes.1]
    exact div_le_div_of_nonneg_right (measureReal_mono (h.inside he) hs) measureReal_nonneg
  have hb := measureReal_mono (h.outside he) hf
  rw [measureReal_sdiff h.far h.measure.2 hi] at hb
  have hl := h.sizes.2
  rw [width_right] at hb hl ⊢
  rw [lt_div_iff₀ (by norm_num)] at hl
  rw [div_lt_iff₀ (by norm_num)]
  linarith

end Tidal.Shooting.Reduce.Five

end ThreeBody.Space
