module

public import ThreeBody.SpaceEarlyForever

/-! # A bound for the external force uniform over both mass fractions. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}

/-- A quadratic upper estimate for the inverse square at a signed displacement.
The sizes of the displacements are measured relative to the observer's distance. -/
lemma upper_sq (ht : -(1/4 : ℝ) ≤ t) : 1/(1+t)^2 ≤ 1-2*t+5*t^2 := by
  have h : 0 < 1+t := by linarith
  rw [div_le_iff₀ (by positivity : 0 < (1+t)^2)]
  have hn : 0 ≤ 2+8*t+5*t^2 := by linarith [sq_nonneg t]
  linarith only [mul_nonneg (sq_nonneg t) hn]

/-- The first moments cancel at the center of mass. The second moment
depends on the product of the mass fractions, at most one quarter. -/
lemma weighted_sq (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
    (hz : |z| ≤ 1/4) :
    a/(1+b*z)^2 + b/(1-a*z)^2 ≤ 13/12 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hbz : -(1/4:ℝ) ≤ b*z := by
    linarith only [mul_le_mul_of_nonneg_left hl hb.le, ha, he]
  have haz : -(1/4:ℝ) ≤ -(a*z) := by
    linarith only [mul_le_mul_of_nonneg_left hu ha.le, hb, he]
  have hab : a*b ≤ 1/4 := by
    linarith only [sq_nonneg (a-b),congrArg (fun x : ℝ => x^2) he]
  have hz' : z^2 ≤ 1/16 := by
    rw [← sq_abs]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hz 2) (by norm_num)
  have hm : (a*b)*z^2 ≤ 1/64 :=
    le_trans (mul_le_mul hab hz' (sq_nonneg _) (by norm_num)) (by norm_num)
  have hh := upper_sq haz
  rw [← sub_eq_add_neg] at hh
  have hi := add_le_add (mul_le_mul_of_nonneg_left (upper_sq hbz) ha.le)
    (mul_le_mul_of_nonneg_left hh hb.le)
  simp only [mul_one_div] at hi
  linarith only [hi,hm,he,congrArg (fun x : ℝ => 5*a*b*z^2*x) he]

lemma mean_sq (ha : 0 < a) (hb : 0 < b) (he : a+b=1) (hr : 0 < r)
    (hz : |z| ≤ r/4) (hu : r+b*z ≤ u) (hv : r-a*z ≤ v) :
    a/u^2+b/v^2 ≤ 13/12/r^2 := by
  have hz' : |z/r| ≤ 1/4 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    linarith
  have hx : 0 < r+b*z := by
    linarith only [hr, mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hb.le,
      mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith) hr.le]
  have hy : 0 < r-a*z := by
    linarith only [hr, mul_le_mul_of_nonneg_left (abs_le.mp hz).2 ha.le,
      mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) hr.le]
  refine le_trans (add_le_add
    (div_le_div_of_nonneg_left ha.le (pow_pos hx 2) (pow_le_pow_left₀ hx.le hu 2))
    (div_le_div_of_nonneg_left hb.le (pow_pos hy 2) (pow_le_pow_left₀ hy.le hv 2))) ?_
  have h := div_le_div_of_nonneg_right (weighted_sq ha hb he hz') (sq_nonneg r)
  rwa [show 1 + b*(z/r) = (r+b*z)/r by field_simp,
    show 1 - a*(z/r) = (r-a*z)/r by field_simp,
    div_pow,div_pow,div_div_eq_mul_div,div_div_eq_mul_div,add_div,
    div_right_comm _ _ (r^2),div_right_comm (b*r^2) _ (r^2),
    mul_div_cancel_right₀ _ (by positivity : r^2 ≠ 0),
    mul_div_cancel_right₀ _ (by positivity : r^2 ≠ 0)] at h

lemma upper_inv (hr : 0 < r) (hu : 0 < u) : 2/u ≤ 1/r + r/u^2 := by
  field_simp
  linarith only [sq_nonneg (r-u)]

lemma mean_linear (ha : 0 < a) (hb : 0 < b) (he : a+b=1) (hr : 0 < r)
    (hu : 0 < u) (hv : 0 < v) (hs : a/u^2+b/v^2 ≤ 13/12/r^2) :
    a/u+b/v ≤ 13/12/r := by
  have hi := add_le_add (mul_le_mul_of_nonneg_left (upper_inv hr hu) ha.le)
    (mul_le_mul_of_nonneg_left (upper_inv hr hv) hb.le)
  have hb' := mul_le_mul_of_nonneg_left hs hr.le
  have hn := congrArg (fun x : ℝ => x / r) he
  have ht : r*(13/12/r^2) = 13/12/r := by field_simp
  rw [ht] at hb'
  have hp : 0 < 1/r := by positivity
  simp only [div_eq_mul_inv] at hi hb' hn hp ⊢
  linarith only [hi,hb',hn,hp]

/-- Fraction of the inner mass carried by B. -/
def left (M : Masses) : ℝ := M.m₂/(M.m₂+M.m₃)
def right (M : Masses) : ℝ := M.m₃/(M.m₂+M.m₃)
def innerMass (M : Masses) : ℝ := M.m₂*M.m₃/(M.m₂+M.m₃)
def outerMass (M : Masses) : ℝ := M.m₁*(M.m₂+M.m₃)/M.total

lemma left_pos (M : Masses) : 0 < left M := div_pos M.h₂ (add_pos M.h₂ M.h₃)
lemma right_pos (M : Masses) : 0 < right M := div_pos M.h₃ (add_pos M.h₂ M.h₃)
lemma inner_pos (M : Masses) : 0 < innerMass M :=
  div_pos (mul_pos M.h₂ M.h₃) (add_pos M.h₂ M.h₃)
lemma outer_pos (M : Masses) : 0 < outerMass M :=
  div_pos (mul_pos M.h₁ (add_pos M.h₂ M.h₃)) M.total_pos
lemma split (M : Masses) : left M + right M = 1 := by
  rw [left,right,← add_div,div_self (add_pos M.h₂ M.h₃).ne']

end Flyout

end ThreeBody.Space
