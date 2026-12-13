module

public import ThreeBody.SpatialDistances

/-! # A finite choice of centers leaving room for the last two evaluations -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

def aim (δ L : ℝ) := 2*L/δ+1

lemma closest (hd : 0 < δ) (hs : |s| ≤ L) :
    ∃ back : Bool, ∃ m : ℕ, (m:ℝ) ≤ aim δ L ∧ |s-center δ back m| ≤ pitch δ / 2 := by
  let m : ℕ := ⌊|s| / pitch δ + 1/2⌋₊
  have hp := pitch_pos hd
  have h₁ : ((m:ℝ) - 1/2) * pitch δ ≤ |s| :=
    (le_div_iff₀ hp).mp (sub_le_iff_le_add.mpr (Nat.floor_le (by positivity)))
  have h₂ : |s| ≤ ((m:ℝ)+1/2) * pitch δ := by
    rw [← div_le_iff₀ hp]
    have hh : |s|/pitch δ + 1/2 < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hh]
  have h₃ : (m:ℝ) ≤ aim δ L := by
    rw [aim,←sub_le_iff_le_add,le_div_iff₀ hd]
    -- The direct estimate with m − 1 works even if m is zero.
    by_cases hu : (m:ℝ) ≤ 1
    · have hL := (abs_nonneg _).trans hs
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hd.le).trans (by positivity)
    linarith only [hs,h₁,hp,mul_le_mul_of_nonneg_left (pitch_lower hd)
      (sub_nonneg.mpr (le_of_not_ge hu))]
  rcases le_total 0 s with h|h
  · refine ⟨false,m,h₃,?_⟩
    rw [center_eq,ite_eq_right (by decide : ¬false = true),abs_le]
    rw [abs_of_nonneg h] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  refine ⟨true,m,h₃,?_⟩
  rw [center_eq,ite_eq_left rfl,abs_le]
  rw [abs_of_nonpos h] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem locate (hd : 0 < δ) (hs : |s| ≤ L) :
    ∃ back : Bool, ∃ m : ℕ, ∃ u : ℝ, (m:ℝ) ≤ aim δ L ∧ |u| < 1/3 ∧
      center δ back m + expanded δ u = s := by
  obtain ⟨back,m,hm,h⟩ := closest hd hs
  exact ⟨back,m,_,hm,residual_third hd h,by rw [expanded_compressed hd,add_sub_cancel]⟩

end Horizon

end ThreeBody.Space
