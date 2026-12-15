module

public import ThreeBody.SpatialPassageResonance

/-! # Energy and angular momentum at a fixed limiting binary phase -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Beyond (ratio)
open Flyout (outerMass innerMass)
variable {X Y : ℝ → E}

lemma periods (hp : 0 < T) : Tendsto (fun n : ℕ => n • T) atTop atTop := by
  simp only [nsmul_eq_mul]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const hp

lemma exterior (M : Masses) (h : LinearPair f) :
    Tendsto (fun t => RadialPhase.outside M (f t)) atTop (𝓝 0) := by
  obtain ⟨hb,hc⟩ := far_sides h
  have hs (i : Side) (h : Individual.far f i) (a : ℝ) :
      Tendsto (fun t => a/distance f i t) atTop (𝓝 0) :=
    Tendsto.const_div_atTop h a
  have he := (hs _ hb (left M)).add (hs _ hc (right M))
  rw [zero_add] at he
  apply he.congr'
  filter_upwards with t
  change left M / ‖(f t).1-(f t).2.1‖ + right M / ‖(f t).1-(f t).2.2‖ = _
  rw [norm_sub_rev (f t).1,norm_sub_rev (f t).1]
  rfl

variable (g : Comparison M f X Y W T)
include g

lemma inner_limits :
    Tendsto (fun n : ℕ => specific M (f (n • T)) (deriv f (n • T))) atTop
      (𝓝 (energy M (X 0) (Y 0))) ∧
    Tendsto (fun n : ℕ => spin (f (n • T)) (deriv f (n • T))) atTop
      (𝓝 (moment (X 0) (Y 0))) := by
  have hx := at_periods (Z:=X) (fun t => (g.law.cycle t).1) g.law.duration g.position
  have hy := at_periods (Z:=Y) (fun t => (g.law.cycle t).2) g.law.duration g.velocity
  exact ⟨((hy.norm.pow 2).div_const 2).sub
    ((tendsto_const_nhds (x:=gm M)).div hx.norm (g.law.clear 0).ne'),
    Average.cross_cont.continuousAt.tendsto.comp (hx.prodMk_nhds hy)⟩

theorem total_cost (he : ∀ᶠ t in atTop, M.energyOf (f t) (deriv f t) ≤ e) :
    innerMass M * energy M (X 0) (Y 0) + outerMass M * (‖W‖^2/2) ≤ e := by
  have hs := periods g.law.duration
  have hu := ((inner_limits g).1.const_mul (innerMass M)).add
    ((((g.speed.comp hs).norm.pow 2).div_const 2).sub
      (((exterior M (regular_lengths g)).comp hs).const_mul
        (Detection.gravity M)) |>.const_mul (outerMass M))
  rw [mul_zero,sub_zero] at hu
  apply le_of_tendsto hu
  filter_upwards [hs.eventually he] with n hn
  rw [RadialPhase.energy_split] at hn
  exact hn

theorem budget (he : ∀ᶠ t in atTop, M.energyOf (f t) (deriv f t) ≤ 0) :
    ratio M * energy M (X 0) (Y 0) + ‖W‖^2/2 ≤ 0 := by
  have hc := total_cost g he
  apply le_of_mul_le_mul_left _ (Flyout.outer_pos M)
  rw [mul_add,←mul_assoc,reduced,mul_zero]
  exact hc

end Tidal.Passage

end ThreeBody.Space
