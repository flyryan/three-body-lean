module

public import ThreeBody.SpatialAxialSwitch

/-! # Two sufficient mass tests for a single contact -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)

namespace Axial

/-- Only the actual system needs to pass. -/
def Allowed (M : Masses) : Prop :=
  Safe (ratioOf M) ∨ 3*ratioOf M*(1-36*share M) ≤ 16

theorem ratio_test (hb : M.m₂+M.m₃ ≤ 6719/1000*M.m₁) : Allowed M :=
  Or.inl (safe_of_small (ratio_pos M) ((div_le_iff₀ M.h₁).mpr hb))

theorem share_test (h : (M.m₂+M.m₃)^2 ≤ 36*M.m₂*M.m₃) : Allowed M := by
  have hp := add_pos M.h₂ M.h₃
  have he : 1-36*share M ≤ 0 := by
    rw [sub_nonpos,share,left,right]
    field_simp
    linarith only [h]
  exact Or.inr ((mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (by norm_num) (ratio_pos M)).le he).trans (by norm_num))

/-- A simple sufficient test that does not involve the spectator mass. -/
theorem comparable (h : M.m₂ ≤ 33*M.m₃) (k : M.m₃ ≤ 33*M.m₂) : Allowed M := by
  apply share_test
  have h₁ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)
  linarith only [h₁,mul_pos M.h₂ M.h₃]

variable {v l : ℝ}

lemma broad (hb : 3*ratioOf M*(1-36*share M) ≤ 16) (hv : 0 ≤ v)
    (hl : 0 < l) (hx : ratioOf M*(1-v^3)=l) :
    imbalance M^2*l/8 < 1-v^2+4*share M*l := by
  have hp := ratio_pos M
  have hn := signed_loss hp hv hl hx
  rw [imbalance_sq]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [mul_le_mul_of_nonneg_right hb hl.le,hn]

lemma separates (h : Allowed M) (hs : signature M=signature N) (hc : marker M=marker N)
    (hn : ratioOf N < ratioOf M)
    (hw : v=weight N/weight M) (hx : l=(ratioOf M-ratioOf N)/(1+ratioOf N)) :
    v^2*imbalance N^2*gain l < 27*(1+l)*imbalance M^2 := by
  have hq := ratio_pos N
  have hv : 0 < v := hw.symm ▸ div_pos (weight_pos N) (weight_pos M)
  have hl : 0 < l := hx.symm ▸ div_pos (sub_pos.mpr hn) (by positivity)
  have hx' : ratioOf M*(1-v^3)=l := by rw [hw,hx,passage hs hc]
  have hm := small_pair hn hs hc
  have hp := lt_of_le_of_lt (sq_nonneg _) hm
  rcases h with h|h
  · have hu : v ≤ 1 := by
      by_contra! h'
      exact (mul_nonpos_of_nonneg_of_nonpos (ratio_pos M).le
        (sub_nonpos.mpr (one_le_pow₀ h'.le))).not_gt (hx'.symm ▸ hl)
    have hh := h v hv.le hu
    rw [gap,hx'] at hh
    calc
      _ = (v^2*gain l)*imbalance N^2 := by ring
      _ ≤ 27*(1+l)*imbalance N^2 :=
        mul_le_mul_of_nonneg_right (sub_nonneg.mp hh) (sq_nonneg _)
      _ < _ := mul_lt_mul_of_pos_left hm (by positivity)
  rcases (gain_nonneg hl.le).eq_or_lt with he|he
  · rw [←he,mul_zero]
    positivity
  rw [loss hs hc hw hx]
  have h₁ := mul_lt_mul_of_pos_right (broad h hv.le hl hx') he
  have h₂ := mul_le_mul_of_nonneg_right (gain_bound hl) hp.le
  linarith only [h₁,h₂]

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
