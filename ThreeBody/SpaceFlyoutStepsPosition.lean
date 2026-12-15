module

public import ThreeBody.SpaceFlyoutStepsExchange

/-! # Locating the switch and quantifying its common minimum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Steps
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Pass
variable {u v w : Pass} (g : Curve φ)

theorem halves (h : Before u v) :
    let δ := u.center g-v.center g
    let b := tie g u v
    62/125*δ ≤ b-v.center g ∧ b-v.center g ≤ 63/125*δ ∧
    62/125*δ ≤ v.map φ b ∧ v.map φ b ≤ 63/125*δ := by
  obtain ⟨hl,hu⟩ := tie_between g h
  have h₁ := u.slope g (u.center_in g) (tie_in g u v) hu.le
  have h₂ := v.slope g (tie_in g u v) (v.center_in g) hl.le
  rw [u.center_zero g] at h₁
  rw [v.center_zero g] at h₂
  have he := tie_at g u v
  unfold balance at he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [he,h₁.1,h₁.2,h₂.1,h₂.2]

theorem height (h : Before u v) (F : Sweep (φ (tie g u v)) (tie g u v)) :
    u.distance F = v.distance F ∧
    (62/125*(u.center g-v.center g))^2/4 ≤ v.distance F ∧
    v.distance F ≤ (63/125*(u.center g-v.center g))^2/4 := by
  have hv := (halves g h).2.2
  have hx := tie_between g h
  have hh : 0 ≤ 62/125*(u.center g-v.center g) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (hx.1.trans hx.2).le)
  refine ⟨(exchange g h F).2.1.mpr rfl,?_⟩
  rw [v.distance_eq F]
  exact ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ hh hv.1 2) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (hh.trans hv.1) hv.2 2) (by norm_num)⟩

/-- On the closed interval between two zero settings the unique switch
maximizes the smaller of the two observed distances. -/
theorem maximize (h : Before u v) (F : Sweep (φ (tie g u v)) (tie g u v))
    (G : Sweep (φ k) k) (hl : v.center g ≤ k) (hu : k ≤ u.center g)
    (hk : k ≠ tie g u v) : min (u.distance G) (v.distance G) < v.distance F := by
  have hy := tie_in g u v
  have ha := G.trial.small
  rcases hk.lt_or_gt with H|H
  · refine lt_of_le_of_lt (min_le_right _ _) ?_
    have h₀ := (v.strict g).monotoneOn (abs_le.mp (v.center_in g)) (abs_le.mp ha) hl
    rw [v.center_zero g] at h₀
    have hx := v.strict g (abs_le.mp ha) (abs_le.mp hy) H
    rw [v.distance_eq G,v.distance_eq F]
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hx h₀ (by decide : (2:ℕ) ≠ 0)) (by norm_num)
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  have h₀ := (u.strict g).monotoneOn (abs_le.mp ha) (abs_le.mp (u.center_in g)) hu
  rw [u.center_zero g] at h₀
  have hx := u.strict g (abs_le.mp hy) (abs_le.mp ha) H
  rw [←(height g h F).1,u.distance_eq G,u.distance_eq F,←neg_sq,←neg_sq (u.depth _ (tie g u v))]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ (neg_lt_neg hx) (neg_nonneg.mpr h₀)
    (by decide : (2:ℕ) ≠ 0)) (by norm_num)

end Tidal.Shooting.Steps

end ThreeBody.Space
