module

public import ThreeBody.SpaceSturmCriterion

/-! # Exact fixed-mass order from three rational inputs -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Classify
open Tidal.LongRange.Impact.ContactSeries
open Tidal.Ejection.Cycle (masses)

/-- The curvature parameter, with value one when the two inner masses agree. -/
def shape (b c : ℚ) : ℚ :=
  let l := b/(b+c)
  let r := c/(b+c)
  1+l*r/(l-r)^2

def relative (a b c : ℚ) : ℚ := 11*((a+b+c)/a-1)

def heavy (a b c : ℚ) : ℕ :=
  if a≤11*(b+c) then 16 else level (shape b c) (relative a b c)

/-- Exact least order at a binary collision for a fixed list of positive
rational masses, with arbitrary positive gravity and no other data. -/
def order (a b c : ℚ) : ℕ :=
  if b≤a ∧ c≤a then heavy a b c
  else if c≤b then heavy b c a else heavy c a b

variable {M : Masses} {a b c : ℚ}

lemma heavy_ok (ha : M.m₁=(a:ℝ)) (hb : M.m₂=(b:ℝ)) (hc : M.m₃=(c:ℝ))
    (hm : M.m₂≤M.m₁ ∧ M.m₃≤M.m₁) (n : ℕ) :
    Suffices M n ↔ heavy a b c ≤ n := by
  unfold heavy
  split
  · rename_i h
    apply sixteen_iff
    apply range_of_bounds
    · rw [ha,hb,hc]
      exact_mod_cast h
    · linarith only [hm.1,M.h₁,M.h₃]
    linarith only [hm.2,M.h₁,M.h₂]
  have hk : (shape b c:ℝ)=curvature M := by
    simp [shape,curvature,contrast,Flyout.left,Flyout.right,hb,hc]
  have hr : (relative a b c:ℝ)=Resolution.offset M := by
    simp [relative,Resolution.offset,Resolution.weight,Masses.total,ha,hb,hc]
  have hp : 0<(relative a b c:ℝ) := hr.symm ▸ offset_pos M
  rw [level_ok _ _ hp,Locator.rational_test,hk,hr,heaviest,ite_eq_left hm]

theorem order_ok (ha : M.m₁=(a:ℝ)) (hb : M.m₂=(b:ℝ)) (hc : M.m₃=(c:ℝ))
    (n : ℕ) : Suffices M n ↔ order a b c ≤ n := by
  have h := heaviest_first M
  unfold heaviest at h
  unfold order
  have h₁ : (M.m₂≤M.m₁ ∧ M.m₃≤M.m₁) ↔ (b≤a ∧ c≤a) := by simp [ha,hb,hc]
  have h₂ : M.m₃≤M.m₂ ↔ c≤b := by simp [hb,hc]
  by_cases h₀ : b≤a ∧ c≤a
  · rw [ite_eq_left h₀]
    exact heavy_ok ha hb hc (h₁.mpr h₀) n
  rw [ite_eq_right h₀]
  rw [ite_eq_right (mt h₁.mp h₀)] at h
  by_cases hu : c≤b
  · rw [ite_eq_left hu,←rotated M n]
    rw [ite_eq_left (h₂.mpr hu)] at h
    exact heavy_ok (M:=masses M) hb hc ha h n
  rw [ite_eq_right hu,←rotated M n,←rotated (masses M) n]
  rw [ite_eq_right (mt h₂.mp hu)] at h
  exact heavy_ok (M:=masses (masses M)) hc ha hb h n

end Classify

end ThreeBody.Space.RootSigns
