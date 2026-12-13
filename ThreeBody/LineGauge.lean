module

public import ThreeBody.OneCutoff

/-! # One continuous scale for the ordinary rays and the collision rays -/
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
lemma line_scaled (hs : s ∈ lineSet) (hr : 0 ≤ r) : r • s ∈ lineSet :=
  ⟨scaled_line hs.1 _,mul_nonneg hr hs.2.1,mul_nonneg hr hs.2.2.1,mul_nonneg hr hs.2.2.2⟩

lemma singular_scaled (hs : ¬ Hill.positive s) (hr : 0 ≤ r) :
    ¬ Hill.positive (r • s) := fun he => hs
  ⟨pos_of_mul_pos_right he.1 hr,pos_of_mul_pos_right he.2.1 hr,pos_of_mul_pos_right he.2.2 hr⟩

/-- Reciprocal of the limiting scale at energy -1, zero on the collision
rays and at the origin. Values off the lineup plane are immaterial. -/
def gauge (A : Axes E) (M : Masses) (s : Triple) : ℝ := by
  classical
  exact if hs : Hill.positive s ∧ OnLine s then
    (one_cutoff A M one_pos hs.1 hs.2).choose⁻¹ else 0

lemma gauge_defined (A : Axes E) (M : Masses) (hs : Hill.positive s) (hl : OnLine s) :
    Cutoff E M 1 s (gauge A M s)⁻¹ := by
  rw [gauge,dite_eq_left (And.intro hs hl),inv_inv]
  exact (one_cutoff A M one_pos hs hl).choose_spec.1

lemma gauge_positive (A : Axes E) (M : Masses) (hs : Hill.positive s) (hl : OnLine s) :
    0 < gauge A M s := inv_pos.mp (gauge_defined A M hs hl).pos

lemma gauge_zero (A : Axes E) (M : Masses) (hs : ¬ Hill.positive s) : gauge A M s = 0 := by
  rw [gauge,dite_eq_right (fun h => hs h.1)]

lemma gauge_nonneg (A : Axes E) (M : Masses) (s : Triple) : 0 ≤ gauge A M s := by
  unfold gauge
  split
  · rename_i h
    exact (inv_pos.mpr (one_cutoff A M one_pos h.1 h.2).choose_spec.1.pos).le
  exact le_rfl

theorem gauge_test (A : Axes E) (M : Masses) (hs : s ∈ lineSet) (hr : 0 ≤ r) :
    (r • s ∈ possible E M 1 ↔ r * gauge A M s < 1) ∧
    (r • s ∈ closure (possible E M 1) ↔ r * gauge A M s ≤ 1) := by
  by_cases hp : Hill.positive s
  · have hg := gauge_defined A M hp hs.1
    have hw := gauge_positive A M hp hs.1
    rw [hg.inside _ hr,hg.limit _ hr,← one_div,lt_div_iff₀ hw,le_div_iff₀ hw]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have ht := all_singular A M one_pos (line_scaled hs hr) (singular_scaled hp hr)
  rw [gauge_zero A M hp,mul_zero]
  exact ⟨iff_of_true ht zero_lt_one,iff_of_true (subset_closure ht) zero_le_one⟩

theorem gauge_scale (A : Axes E) (M : Masses) (hs : s ∈ lineSet) (hr : 0 ≤ r) :
    gauge A M (r • s) = r * gauge A M s := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,zero_smul,zero_mul,gauge_zero A M (by simp [Hill.positive])]
  by_cases hp : Hill.positive s
  · have hu := gauge_defined A M hp hs.1
    have hv := gauge_defined A M (scaled_positive hp h) (scaled_line hs.1 r)
    have hb := hv.boundary
    rw [smul_smul] at hb
    have hw := one_boundary A one_pos hp hs.1 (mul_pos hv.pos h) hu.pos hb hu.boundary
    have hl := gauge_positive A M hp hs.1
    have hi := gauge_positive A M (scaled_positive hp h) (scaled_line hs.1 r)
    field_simp at hw
    linarith only [hw]
  rw [gauge_zero A M hp,gauge_zero A M (singular_scaled hp hr),mul_zero]

end Edge

end ThreeBody.Release
