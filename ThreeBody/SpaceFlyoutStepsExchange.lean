module

public import ThreeBody.SpaceFlyoutStepsDivider

/-! # Pairwise comparison, including a pass versus the late limit -/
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

theorem balance_neg (u v : Pass) (hk : |k| ≤ 1/100) :
    balance u v φ k < 0 ↔ k < tie g u v := by
  rw [←tie_at g u v]
  exact (balance_strict u v g).lt_iff_lt (abs_le.mp hk) (abs_le.mp (tie_in g u v))

theorem balance_pos (u v : Pass) (hk : |k| ≤ 1/100) :
    0 < balance u v φ k ↔ tie g u v < k := by
  rw [←tie_at g u v]
  exact (balance_strict u v g).lt_iff_lt (abs_le.mp (tie_in g u v)) (abs_le.mp hk)

lemma exchange_value (F : Sweep (φ k) k) (u v : Pass) :
    4*(v.distance F - u.distance F) =
      balance u v φ k * (v.map φ k-u.map φ k) := by
  rw [u.distance_eq F,v.distance_eq F,balance,Pass.map,Pass.map]
  ring

/-- For any two distinct observations there is one switch in which
one is closer. For the limiting observation compare with the liminf. -/
theorem exchange (h : Before u v) (F : Sweep (φ k) k) :
    (u.distance F < v.distance F ↔ tie g u v < k) ∧
    (u.distance F = v.distance F ↔ k = tie g u v) ∧
    (v.distance F < u.distance F ↔ k < tie g u v) := by
  have hs := sub_pos.mpr (h.lt F)
  have hk := F.trial.small
  rw [←balance_pos g u v hk,←tie_iff g u v hk,←balance_neg g u v hk]
  have he := exchange_value F u v
  have hp : 0*(v.map φ k-u.map φ k) < balance u v φ k*(v.map φ k-u.map φ k)
      ↔ 0 < balance u v φ k := mul_lt_mul_iff_left₀ hs
  have hn : balance u v φ k*(v.map φ k-u.map φ k) < 0*(v.map φ k-u.map φ k)
      ↔ balance u v φ k < 0 := mul_lt_mul_iff_left₀ hs
  rw [zero_mul,←he] at hp hn
  have hi : u.distance F < v.distance F ↔ 0 < balance u v φ k := by
    rw [←hp]
    constructor <;> intro h₀ <;> linarith only [h₀]
  have hj : v.distance F < u.distance F ↔ balance u v φ k < 0 := by
    rw [←hn]
    constructor <;> intro h₀ <;> linarith only [h₀]
  refine ⟨hi,?_,hj⟩
  rw [eq_iff_le_not_lt,←not_lt,hj,hi]
  exact ⟨fun h₀ => le_antisymm (not_lt.mp h₀.2) (not_lt.mp h₀.1),
    fun h₀ => ⟨h₀.not_lt,h₀.not_gt⟩⟩

lemma tie_later (w : Pass) (h : Before u v) : tie g w v < tie g w u := by
  have ha := tie_in g w u
  obtain ⟨F⟩ := g.pull ha
  apply (balance_pos g w v ha).mp
  rw [←tie_at g w u]
  exact add_lt_add_right (h.lt F) _

lemma tie_between (h : Before u v) :
    v.center g < tie g u v ∧ tie g u v < u.center g := by
  constructor
  · rw [tie_symm g u v,←tie_same g v]
    exact tie_later g v h
  rw [←tie_same g u]
  exact tie_later g u h

end Tidal.Shooting.Steps

end ThreeBody.Space
