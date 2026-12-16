module

public import ThreeBody.SpaceFlyoutCoulombOrbitDecode

/-! # How two measured combinations constrain the mass split -/
@[expose] public section
noncomputable section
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

open Ejection.Cycle (masses)
open Inertia (Reading Fate Mode Report Listed Named Shows Facts Pace Distances)
local notation "rot" => Ejection.Cycle.next
variable {m : Mode} {Q' V' : Triple3} {U' : E}

open BinaryEnd (Prediction RadiusLaw Decode)
open Inertia (BoundMark DriftMark marker UnboundedTrace)
variable {δ' θ' : ℝ}
lemma total_sum (M : Masses) : M.total = M.m₁+(M.m₂+M.m₃) := add_assoc _ _ _

lemma mass_combo (M : Masses) :
    coefficient M ^ 2 = 4*M.G^2*(M.m₂*M.m₃)^3/(M.m₂+M.m₃) := by
  rw [coefficient,mul_pow,Real.sq_sqrt (inner_pos M).le,binding,innerMass,←mul_div_assoc]
  ring

lemma pair_cap (M : Masses) : 16*coefficient M^2 ≤ M.G^2*(M.m₂+M.m₃)^5 := by
  have h := add_pos M.h₂ M.h₃
  have hx := pow_le_pow_left₀
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_pos M.h₂ M.h₃).le)
    (show 4*(M.m₂*M.m₃) ≤ (M.m₂+M.m₃)^2 by nlinarith [sq_nonneg (M.m₂-M.m₃)]) 3
  rw [mass_combo,←mul_div_assoc,div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg M.G)]

def SamePair (M N : Masses) :=
  M.m₁ = N.m₁ ∧ (M.m₂=N.m₂ ∧ M.m₃=N.m₃ ∨ M.m₂=N.m₃ ∧ M.m₃=N.m₂)

/-- Only the true system needs to meet this sufficient inequality. -/
def Dominant (M : Masses) := M.G^2*M.m₁^5 < 16*coefficient M^2

structure Comparable (M N : Masses) : Prop where
  gravity : M.G=N.G
  total : M.total=N.total
  external : marker M = marker N
  internal : coefficient M = coefficient N

namespace Comparable
variable (j : Comparable M N)
include j

lemma outside : outerMass M = outerMass N := by
  have he := j.external
  rw [Inertia.marker,Inertia.marker,j.gravity,j.total,
    mul_right_inj' (sq_pos_of_pos (mul_pos N.grav N.total_pos)).ne'] at he
  exact (pow_left_inj₀ (outer_pos M).le (outer_pos N).le (by decide : (3:ℕ) ≠ 0)).mp he

lemma split : M.m₁=N.m₁ ∨ M.m₁=N.m₂+N.m₃ := by
  have he := j.outside
  rw [outerMass,outerMass,j.total,div_left_inj₀ N.total_pos.ne'] at he
  have hs : M.m₂+M.m₃ = N.m₁+(N.m₂+N.m₃)-M.m₁ := by
    linarith only [total_sum M,j.total,total_sum N]
  rw [hs] at he
  have ho := mul_eq_zero.mp
    (show (M.m₁-N.m₁)*(M.m₁-(N.m₂+N.m₃)) = 0 by linarith only [he])
  simpa only [sub_eq_zero] using ho

lemma agree (h : M.m₁=N.m₁) : SamePair M N := by
  have hs : M.m₂+M.m₃ = N.m₂+N.m₃ := by linarith only [total_sum M,h,j.total,total_sum N]
  have hc := congrArg (fun u : ℝ => u^2) j.internal
  change coefficient M ^ 2 = coefficient N ^ 2 at hc
  rw [mass_combo,mass_combo,j.gravity,hs,div_left_inj₀ (add_pos N.h₂ N.h₃).ne',
    mul_right_inj' (mul_pos (by norm_num) (sq_pos_of_pos N.grav)).ne'] at hc
  have hp := (pow_left_inj₀ (mul_pos M.h₂ M.h₃).le (mul_pos N.h₂ N.h₃).le
    (by decide : (3:ℕ) ≠ 0)).mp hc
  have he : (M.m₂-N.m₂)*(M.m₂-N.m₃) = 0 := by
    linarith only [hp,congrArg (fun r => M.m₂*r) hs]
  refine ⟨h,?_⟩
  rcases mul_eq_zero.mp he with h|h
  · left; constructor <;> linarith only [hs,h]
  right; constructor <;> linarith only [hs,h]

lemma dominant (hd : Dominant M) : SamePair M N := by
  apply j.agree
  refine j.split.resolve_right fun h => ?_
  rw [Dominant,j.internal,j.gravity,h] at hd
  exact hd.not_ge (pair_cap N)

end Comparable

end Echo

end Tidal.LongRange

end ThreeBody.Space
