module

public import ThreeBody.DatedLine

/-! # Every collinear collision target admits every positive duration -/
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

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

open Binary

lemma ray_collision [ProperSpace E] (A : Axes E) (M : Masses) (hs : s ∈ lineSet)
    (hn : ¬ Hill.positive s) (ha : 0 < a) : Reachable E M 1 (a • s) := by
  have hl := Hill.scaled_line hs.1 a
  have hp : 0 ≤ (a • s).1 := mul_nonneg ha.le hs.2.1
  have hq : 0 ≤ (a • s).2.1 := mul_nonneg ha.le hs.2.2.1
  have hr : 0 ≤ (a • s).2.2 := mul_nonneg ha.le hs.2.2.2
  have hh : ¬ Hill.positive (a • s) := by
    simp only [Hill.positive,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pos_iff_of_pos_left ha]
    exact hn
  generalize a • s = y at hl hp hq hr hh ⊢
  rcases y with ⟨x,y,z⟩
  simp only [OnLine,Hill.positive] at hl hp hq hr hh
  have hw : (x = 0 ∧ y = 0 ∧ z = 0) ∨
      (x = 0 ∧ 0 < y ∧ z = y) ∨ (y = 0 ∧ 0 < x ∧ z = x) ∨ (z = 0 ∧ 0 < x ∧ y = x) := by
    grind
  rcases hw with ⟨rfl,rfl,rfl⟩|⟨rfl,hy,rfl⟩|⟨rfl,hx,rfl⟩|⟨rfl,hx,rfl⟩
  · exact ⟨_,origin_hit A M one_pos⟩
  · exact (all_binary A M one_pos hy).1.exists
  · exact (all_binary A M one_pos hx).2.1.exists
  exact (all_binary A M one_pos hx).2.2.exists

/-- Fix the colliding labels, the point of collision and the third body's
position, possibly the same point. Any positive flight time is allowed. -/
theorem dated_collision [ProperSpace E] (A : Axes E) (M : Masses)
    (hq : lineup Q) (hn : ¬ Hill.positive (distances Q)) (ht : 0 < T) :
    DatedLine M T Q := by
  let b := max 1 (timeBound M 1/T)
  have hb : 1 ≤ b := le_max_left _ _
  have hb' := one_pos.trans_le hb
  have hw : timeBound M 1 ≤ factor b * T := by
    apply (div_le_iff₀ ht).mp
    exact (le_max_right _ _).trans (le_mul_of_one_le_right hb'.le
      (by simpa using Real.sqrt_le_sqrt hb))
  obtain ⟨q,v,H,he⟩ := Family.line_duration A
    (fun a ha => ray_collision A M (line_mem hq) hn ha.1) hb' ht hw
  exact date_of_lengths H he

/-- Of all collinear targets, exactly those with a collision can occur
at every positive time as the first lineup of a release from rest. -/
theorem every_time_iff [ProperSpace E] (A : Axes E) (M : Masses) (hq : lineup Q) :
    (∀ T : ℝ, 0 < T → DatedLine M T Q) ↔ ¬ Hill.positive (distances Q) := by
  refine ⟨fun h hs => ?_,fun hn _ ht => dated_collision A M hq hn ht⟩
  have hw := minimumTime_pos M (Hill.potential_pos M hs)
  exact (half_lt_self hw).not_ge (ordinary_delay (h _ (half_pos hw)) hs)

end Slice

end ThreeBody.Release
