module

public import Tide.Diff
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

variable {f g : ℝ → ℂ} {p : ℤ} {x y e : ℝ}

/-- A primitive whose derivative is bounded by the derivative of an increasing
barrier has oscillation at most the increase of the barrier. -/
lemma fence {B B' : ℝ → ℝ} (h : x ≤ y) (u : ∀ t ∈ Icc x y, HasDerivAt f (g t) t)
    (v : ∀ t ∈ Icc x y, HasDerivAt B (B' t) t) (k : ∀ t ∈ Icc x y, ‖g t‖ ≤ B' t) :
    ‖f y - f x‖ ≤ B y - B x := by
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f:=fun t=>f t-f x) (f':=g) (B:=fun t=>B t-B x) (B':=B') (a:=x) (b:=y)
    _ _ _ _ _ _ (right_mem_Icc.mpr h)
  · exact fun t j=>((u t j).sub_const _).continuousAt.continuousWithinAt
  · exact fun t j=>((u t (Ico_subset_Icc_self j)).sub_const _).hasDerivWithinAt
  · simp
  · exact fun t j=>((v t j).sub_const _).continuousAt.continuousWithinAt
  · exact fun t j=>((v t (Ico_subset_Icc_self j)).sub_const _).hasDerivWithinAt
  · exact fun t j=>k t (Ico_subset_Icc_self j)

lemma major (h : x ≤ y) (a : 0 < x) (hp : 0 < p) (he : 0 < e)
    (u : ∀ t ∈ Icc x y, HasDerivAt f (g t) t)
    (k : ∀ t ∈ Icc x y, t^(p+1)*‖g t‖ ≤ e) :
    x^p * ‖f y - f x‖ ≤ e := by
  have hb (t) (j : t∈Icc x y) : 0<t := lt_of_lt_of_le a j.1
  have v (t) (j : t∈Icc x y) :
      HasDerivAt (fun r=> -e*r^(-p)) (e*p*t^(-(p+1))) t := by
    convert (hasDerivAt_zpow (-p) t (.inl (hb t j).ne')).const_mul (-e) using 1
    rw [Int.cast_neg,show -p-1=-(p+1) by ring]
    ring
  have bnd (t) (j : t∈Icc x y) : ‖g t‖ ≤ e*p*t^(-(p+1)) := by
    have l : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ p by omega)
    rw [zpow_neg,←div_eq_mul_inv,le_div_iff₀ (zpow_pos (hb t j) _),mul_comm]
    exact (k t j).trans (le_mul_of_one_le_right he.le l)
  have v' := fence h u v bnd
  have m := mul_le_mul_of_nonneg_left v' (zpow_pos a p).le
  rw [mul_sub,show x^p*(-e*x^(-p))= -e by rw [zpow_neg,mul_left_comm,mul_inv_cancel₀
    (zpow_pos a p).ne',mul_one]] at m
  have ne : x^p*(-e*y^(-p))≤0 := mul_nonpos_of_nonneg_of_nonpos (zpow_pos a p).le
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (zpow_pos (a.trans_le h) _).le)
  linarith

end Tide
