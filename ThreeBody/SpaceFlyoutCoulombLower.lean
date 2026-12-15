module

public import ThreeBody.SpaceFlyoutCoulombAnswer

/-! # Quadratic rational lower bounds for a reciprocal distance -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Enclosures hiding Point point
open Search (Positions Point point realize)
variable {p : Problem} {m : ℕ}

open BoundedPair (Trial Five spare)

def belowQ (z : ℚ) : ℕ → ℚ
  | 0 => 2/(1+z)
  | n+1 => let u := belowQ z n; 2*u/(1+z*u^2)

lemma unit_step {r u : ℝ} (hr : 0 < r) :
    1 - (2*u/(1+r^2*u^2))*r = (1-u*r)^2/(1+r^2*u^2) := by
  have : 0 < 1+r^2*u^2 := by positivity
  field_simp
  ring

lemma upper_error {z : ℚ} (hr : 0 < r) (hz : (z : ℝ) = r^2) (n : ℕ) :
    1 - (belowQ z n : ℝ)*r ∈ Icc 0 ((1 - (2/(1+r^2))*r)^(2^n : ℕ)) := by
  induction n with
  | zero =>
    simp only [belowQ,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,hz,
      pow_zero,pow_one,mem_Icc,le_refl,and_true]
    have h := unit_step (u:=1) hr
    simp only [mul_one,one_pow,one_mul] at h
    rw [h]; positivity
  | succ n ih =>
    simp only [belowQ,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_pow,hz,unit_step hr,mem_Icc,pow_succ (2:ℕ),pow_mul]
    refine ⟨by positivity,?_⟩
    exact (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (by positivity))).trans
      (pow_le_pow_left₀ ih.1 ih.2 2)

lemma below_le {z : ℚ} (hr : 0 < r) (hz : (z : ℝ) = r^2) (n : ℕ) :
    (belowQ z n : ℝ) ≤ 1/r := by
  exact (le_div_iff₀ hr).mpr (sub_nonneg.mp (upper_error hr hz n).1)

lemma below_limit {z : ℚ} (hr : 0 < r) (hz : (z : ℝ) = r^2) :
    Tendsto (fun n => (belowQ z n : ℝ)) atTop (𝓝 (1/r)) := by
  have h₁ : 0 ≤ 1 - (2/(1+r^2))*r := by
    have h := unit_step (u:=1) hr
    simp only [mul_one,one_pow,one_mul] at h
    rw [h]; positivity
  have h₂ : 1 - (2/(1+r^2))*r < 1 := sub_lt_self _ (by positivity)
  have h₃ : Tendsto (fun n : ℕ => 1 - (belowQ z n : ℝ)*r) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ))))
      (fun n => (upper_error hr hz n).1) (fun n => (upper_error hr hz n).2)
  have h₄ := ((tendsto_const_nhds (x:=(1:ℝ))).sub h₃).div_const r
  simpa only [sub_zero,sub_sub_cancel,mul_div_cancel_right₀ _ hr.ne'] using h₄

end Tidal.LongRange

end ThreeBody.Space
