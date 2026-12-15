module

public import ThreeBody.SpaceFlyoutStepsRising

/-! # A unique divider between the velocity settings for two passes -/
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

/-- A finite pass precedes any higher index, and also the limiting
measurement. -/
def Before : Pass → Pass → Prop
  | .atIndex n, .atIndex m => n < m
  | .atIndex _, .final => True
  | .final, _ => False

theorem Before.lt (h : Before u v) (F : Sweep (φ k) k) :
    u.map φ k < v.map φ k := by
  cases u with
  | final => exact False.elim (by cases v <;> exact h)
  | atIndex n =>
    cases v with
    | final => exact below F n
    | atIndex m => exact rising F (show n < m from h)

def balance (u v : Pass) (φ : ℝ → ℝ) (k : ℝ) := u.map φ k + v.map φ k

lemma balance_strict (u v : Pass) (g : Curve φ) :
    StrictMonoOn (balance u v φ) (Icc (-(1/100)) (1/100)) :=
  fun _ ha _ hb h => add_lt_add (u.strict g ha hb h) (v.strict g ha hb h)

lemma divider (u v : Pass) (g : Curve φ) :
    ∃! k, |k| ≤ 1/100 ∧ balance u v φ k = 0 := by
  have h₁ (i : Pass) : i.map φ (-(1/100)) < 0 := by
    linarith only [(abs_le.mp (i.shift g (k:=-(1/100)) (by norm_num))).2]
  have h₂ (i : Pass) : 0 < i.map φ (1/100) := by
    linarith only [(abs_le.mp (i.shift g (k:=1/100) (by norm_num))).1]
  have hm : 0 ∈ Icc (balance u v φ (-(1/100))) (balance u v φ (1/100)) :=
    ⟨(add_neg (h₁ u) (h₁ v)).le,(add_pos (h₂ u) (h₂ v)).le⟩
  have hc : ContinuousOn (balance u v φ) (Icc (-(1/100)) (1/100)) :=
    (u.continuous g).add (v.continuous g)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num) hc hm
  exact ⟨a,⟨abs_le.mpr ha,he⟩,fun _ h => (balance_strict u v g).injOn (abs_le.mp h.1)
    ha (h.2.trans he.symm)⟩

def tie (g : Curve φ) (u v : Pass) := (divider u v g).exists.choose

lemma tie_in (u v : Pass) : |tie g u v| ≤ 1/100 := (divider u v g).exists.choose_spec.1

lemma tie_at (u v : Pass) : balance u v φ (tie g u v) = 0 :=
  (divider u v g).exists.choose_spec.2

lemma tie_iff (u v : Pass) (hk : |k| ≤ 1/100) :
    balance u v φ k = 0 ↔ k = tie g u v :=
  ⟨fun h => (divider u v g).unique ⟨hk,h⟩ (divider u v g).exists.choose_spec, by
    rintro rfl;exact tie_at g u v⟩

lemma tie_symm (u v : Pass) : tie g u v = tie g v u := by
  apply (tie_iff g v u (tie_in g u v)).mp
  rw [balance,add_comm]
  exact tie_at g u v

lemma tie_same (u : Pass) : tie g u u = u.center g := by
  symm
  apply (tie_iff g u u (u.center_in g)).mp
  rw [balance,u.center_zero g,zero_add]

end Tidal.Shooting.Steps

end ThreeBody.Space
