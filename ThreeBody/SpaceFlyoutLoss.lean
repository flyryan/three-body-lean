module

public import ThreeBody.SpaceFlyoutGuard

/-! # Paying the future external work and torque with explicit reserves -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

variable {R g k N X Y : ℝ}

lemma outer_gain (hL : 0 < L) (hd : 2*L < R) (hs : 0 < s)
    (hk : 16*N < 3*s^2*R) :
    (s/2)^2 < s^2 - 2*N/(R-L) := by
  have hp : 0 < R-L := by linarith
  rw [lt_sub_comm,div_lt_iff₀ hp]
  linarith only [hk,mul_lt_mul_of_pos_left hd (pow_pos hs 2)]

lemma fourth (hL : 0 < L) (hd : 2*L < R) : R^4 ≤ 16*(R-L)^4 := by
  have ha : 0 ≤ R := by linarith
  have h := pow_le_pow_left₀ ha (show R ≤ 2*(R-L) by linarith) 4
  rw [mul_pow] at h
  norm_num at h
  exact h

lemma work_paid (hL : 0 < L) (hd : 2*L < R) (hs : 0 < s) (hg : 0 < g) (hk : 0 < k)
    (hw : 32*g^2*L^3 < k*s^2*R^4) :
    2*g*√(k*L/2)/(2*(s/2)*(R-L)^2) < k/L := by
  have hp : 0 < R-L := by linarith
  rw [div_lt_div_iff₀ (by positivity) hL]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  have hq : 2*g^2*L^3 < k*s^2*(R-L)^4 := by
    linarith only [hw,mul_le_mul_of_nonneg_left (fourth hL hd)
      (by positivity : 0 ≤ k*s^2)]
  rw [mul_pow (2*g*_) L,mul_pow (2*g),Real.sq_sqrt (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hq hk]

lemma torque_paid (hL : 0 < L) (hd : 2*L < R) (hs : 0 < s) (hg : 0 < g) (hj : 0 ≤ j)
    (hw : 36*g^2*L^4 < j^2*s^2*R^4) :
    (3/2*g*L^2)/(2*(s/2)*(R-L)^2) < j := by
  have hp : 0 < R-L := by linarith
  rw [div_lt_iff₀ (by positivity)]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  linarith only [hw,mul_le_mul_of_nonneg_left (fourth hL hd)
    (by positivity : 0 ≤ j^2*s^2)]

def remainder (M : Masses) (P Z : Triple3) :=
  ‖spin P Z‖ - (3/2*attraction M*length M P Z^2) /
    (2*(Flyout.speed M P Z/2)*(outerRadius M P-length M P Z)^2)

lemma Guard.remaining (h : Guard M P Z) : 0 < remainder M P Z :=
  sub_pos.mpr <| torque_paid h.size h.distance h.outward (positive_attraction M)
    (norm_nonneg _) h.torque

def Guard.settings (h : Guard M P Z) : Bounds M :=
  ⟨length M P Z,1,Flyout.speed M P Z/2,remainder M P Z,h.size,left_unit M,
    right_unit M,div_pos h.outward (by norm_num),h.remaining⟩

lemma Guard.cached_gap (h : Guard M P Z) :
    h.settings.gap P = outerRadius M P-length M P Z := by
  change outerRadius M P-1*length M P Z = _
  rw [one_mul]

lemma Guard.passes (h : Guard M P Z) : h.settings.Check P Z := by
  have hd := h.distance
  have hl := h.size
  refine ⟨by rw [h.cached_gap]; linarith only [hl,hd],h.outward,?_,?_,?_⟩
  · rw [Bounds.surplus,h.cached_gap]
    exact (outer_gain hl hd h.outward h.kinetic).le
  · have a := work_paid hl hd h.outward (positive_attraction M) (gm_pos M) h.work
    have b := (div_le_iff₀ hl).mpr (product_bounds h.regular h.bound).1
    rw [Bounds.tail,h.cached_gap]
    change specific M P Z + 2*attraction M*√(gm M*length M P Z/2) /
      (2*(Flyout.speed M P Z/2)*(outerRadius M P-length M P Z)^2) <
      -(gm M/length M P Z)
    rw [mul_div_assoc] at b
    linarith only [a,b]
  · rw [Bounds.tail,h.cached_gap]
    change remainder M P Z + 3/2*attraction M*length M P Z^2 /
      (2*(Flyout.speed M P Z/2)*(outerRadius M P-length M P Z)^2) ≤ _
    exact (sub_add_cancel _ _).le

end Detection

end Tidal

end ThreeBody.Space
