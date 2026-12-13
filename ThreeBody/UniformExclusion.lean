module

public import ThreeBody.MassMargin

/-! # A common forbidden interval for all three orders and all choices of spacing -/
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

namespace Spread
open Sundman

open Hill
variable {s : Triple} [CompleteSpace E]

theorem uniform_closure (hh : 0 < h) (hs : Hill.positive s)
    (hx : s ∈ closure (possible E M h)) :
    h^2 * margin M ≤ potential M s^2 := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hb := (potential_cont M hs).continuousWithinAt (s := possible E M h)
  apply ge_of_tendsto (hb.tendsto.pow 2)
  filter_upwards [self_mem_nhdsWithin,(ordinary_near hs).filter_mono nhdsWithin_le_nhds] with y hy hp
  obtain ⟨X,rfl⟩ := hy
  obtain ⟨T,q,v,H,he,_,hw⟩ := firstMap_spec X
  rw [← hw] at hp ⊢
  exact end_floor H hh he hp

theorem fraction (hh : 0 < h) (hs : Hill.positive s) (he : potential M s = h) (hr : 0 < r)
    (hx : r • s ∈ closure (possible E M h)) : r^2 * margin M ≤ 1 := by
  have hw := uniform_closure hh (scaled_positive hs hr) hx
  rw [scaled_potential,he,div_pow,le_div_iff₀ (pow_pos hr 2)] at hw
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  linarith only [hw]

theorem interval (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hh : 0 < h) (hs : Hill.positive s) (hl : OnLine s) (he : potential M s = h)
    (hr : 0 < r) (hu : r < 1) (hw : 1 < r^2 * margin M) :
    r • s ∈ lineSet ∧ Hill.positive (r • s) ∧ h < potential M (r • s) ∧
      r • s ∉ closure (possible E M h) := by
  have hp := scaled_positive hs hr
  refine ⟨⟨scaled_line hl r,hp.1.le,hp.2.1.le,hp.2.2.le⟩,hp,?_,
    fun hx => hw.not_ge (fraction hh hs he hr hx)⟩
  rw [scaled_potential,he,lt_div_iff₀ hr]
  exact mul_lt_of_lt_one_right hh hu

theorem equal_factor (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃) :
    margin M = 2593/2592 := by
  have hz : portion M = 1/3 := by
    have := M.h₃
    simp only [portion,weakest,massSum,hm.1,hm.2,min_self]
    field_simp
    ring
  rw [margin,hz]
  norm_num

theorem equal_exclusion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hh : 0 < h) (hs : Hill.positive s) (hl : OnLine s) (he : potential M s = h)
    (hr : 99981/100000 ≤ r) (hu : r < 1) :
    r • s ∈ lineSet ∧ Hill.positive (r • s) ∧ h < potential M (r • s) ∧
      r • s ∉ closure (possible E M h) := by
  have hw := pow_le_pow_left₀ (by norm_num) hr 2
  apply interval E hh hs hl he (by linarith only [hr]) hu
  rw [equal_factor hm]
  linarith only [hw]

end Spread

end ThreeBody.Release
