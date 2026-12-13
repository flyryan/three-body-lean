module

public import ThreeBody.EscapeIntegrals

/-! # Geometry during the initial climb to height two thirds -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

def floorD (y : ℝ) := √(1/4+3*y^2/4)

lemma floor_sq (y : ℝ) : floorD y ^ 2 = 1/4+3*y^2/4 := Real.sq_sqrt (by positivity)

lemma floor_min (y : ℝ) : 1/2 ≤ floorD y := by
  apply le_of_sq_le_sq _ (show 0 ≤ floorD y from Real.sqrt_nonneg _)
  rw [floor_sq]
  linarith only [sq_nonneg y]

lemma floor_pos (y : ℝ) : 0 < floorD y := lt_of_lt_of_le (by norm_num) (floor_min y)

lemma floor_start : floorD 0 = 1/2 := by
  apply (sq_eq_sq₀ (floor_pos _).le (by norm_num)).mp
  rw [floor_sq]
  norm_num

def wall (a Y : ℝ → ℝ) (t : ℝ) := a t^2 + Y t^2/2
def vx (a b : ℝ → ℝ) (t : ℝ) := 2*b t/a t
def thrust (a b Y Q : ℝ → ℝ) (t : ℝ) := vx a b t + Y t*Q t

structure Rising (a b Y Q h : ℝ → ℝ) (T : ℝ) : Prop extends Reference a b Y Q h T where
  up : ∀ t ∈ Icc 0 T, 1/3 ≤ Q t

structure Guard (a b Y Q h : ℝ → ℝ) (T : ℝ) : Prop extends Rising a b Y Q h T where
  roof : ∀ t ∈ Icc 0 T, Y t ≤ 2/3
  barrier : ∀ t ∈ Icc 0 T, 1 ≤ wall a Y t

namespace Rising
variable (H : Rising a b Y Q h T)
include H

lemma shorten (ht : t ≤ T) : Rising a b Y Q h t :=
  ⟨H.toReference.prefix ht,fun _ i => H.up _ (Icc_subset_Icc_right ht i)⟩

lemma Q_pos (ht : t ∈ Icc 0 T) : 0 < Q t := lt_of_lt_of_le (by norm_num) (H.up _ ht)

lemma climb : MonotoneOn Y (Icc 0 T) := by
  intro v hv w hw hvw
  apply increasing hvw
  intro r hr
  have hi : r ∈ Icc 0 T := ⟨hv.1.trans hr.1,hr.2.trans hw.2⟩
  exact ⟨_,H.dY _ hi,mul_nonneg (sq_nonneg _) (H.Q_pos hi).le⟩

lemma height (ht : t ∈ Icc 0 T) : 0 ≤ Y t :=
  H.Y0.symm.trans_le (H.climb (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)

lemma slow (ht : t ∈ Icc 0 T) : Q t ≤ 77/20 := by
  rw [← H.Q0]
  apply decreasing ht.1
  intro r hr
  have hi := Icc_subset_Icc_right ht.2 hr
  have := H.pos _ hi
  have := H.height hi
  refine ⟨_,H.dQ _ hi,?_⟩
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (H.height hi)) (by positivity)

end Rising

namespace Guard
variable (H : Guard a b Y Q h T)
include H

lemma base (ht : t ∈ Icc 0 T) : 7/9 ≤ a t^2 := by
  have hb := H.barrier _ ht
  unfold wall at hb
  linarith only [hb,pow_le_pow_left₀ (H.height ht) (H.roof _ ht) 2]

lemma nonzero (ht : t ∈ Icc 0 T) : a t ≠ 0 :=
  by
    intro hz
    have hh := H.base ht
    rw [hz] at hh
    norm_num at hh

lemma d_upper (ht : t ∈ Icc 0 T) : floorD (Y t) < 77/100 := by
  apply (sq_lt_sq₀ (floor_pos _).le (by norm_num : (0:ℝ) ≤ 77/100)).mp
  rw [floor_sq]
  linarith only [pow_le_pow_left₀ (H.height ht) (H.roof _ ht) 2]

lemma d_lower (ht : t ∈ Icc 0 T) : floorD (Y t) ≤ sep (a t) (Y t) := by
  apply le_of_sq_le_sq _ (H.pos _ ht).le
  rw [floor_sq,sep_sq]
  have hb := H.barrier _ ht
  unfold wall at hb
  have hp : 0 ≤ 1 - Y t^2/2 := by
    linarith only [pow_le_pow_left₀ (H.height ht) (H.roof _ ht) 2]
  have hh := pow_le_pow_left₀ hp (show 1-Y t^2/2 ≤ a t^2 by linarith only [hb]) 2
  nlinarith only [hh,sq_nonneg (Y t^2)]

end Guard

end ThreeBody.Release.Escape
