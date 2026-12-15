module

public import ThreeBody.SpaceFlyoutStepsEnvelope

/-! # The safest launch between adjacent contact velocities -/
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

theorem right (F : Sweep (φ k) k) (h : cut g n ≤ k) (hu : k ≤ g.contact n) :
    minimum F.f = lengthAt F.f (F.date n) := by
  symm
  rw [equal_time F (F.date_pos n).le,at_date g F]
  refine ⟨h,fun m he => hu.trans ?_⟩
  rw [he]
  exact (interlace g m).1.le

theorem left (F : Sweep (φ k) k) (h : g.contact (n+1) ≤ k) (hu : k ≤ cut g n) :
    minimum F.f = lengthAt F.f (F.date (n+1)) := by
  symm
  rw [equal_time F (F.date_pos (n+1)).le,at_date g F,slot_succ]
  exact ⟨(interlace g (n+1)).2.le.trans h,hu⟩

theorem either (F : Sweep (φ k) k) (h : k ∈ Icc (g.contact (n+1)) (g.contact n)) :
    minimum F.f = min (lengthAt F.f (F.date n)) (lengthAt F.f (F.date (n+1))) := by
  apply le_antisymm (le_min (le_time _ (F.date_pos n).le) (le_time _ (F.date_pos _).le))
  rcases le_total k (cut g n) with h₁|h₁
  · rw [left g F h.1 h₁]
    exact min_le_right _ _
  rw [right g F h₁ h.2]
  exact min_le_left _ _

theorem optimum (n : ℕ) (F : Sweep (φ (cut g n)) (cut g n))
    (G : Sweep (φ k) k) (h : k ∈ Icc (g.contact (n+1)) (g.contact n)) (hne : k ≠ cut g n) :
    minimum G.f < minimum F.f := by
  rw [either g G h,left g F (interlace g n).1.le le_rfl]
  apply maximize g (show Before (atIndex n) (atIndex (n+1)) from Nat.lt_succ_self n)
    F G _ _ hne
  · rw [nth_center g]; exact h.1
  rw [nth_center g]; exact h.2

/-- The best attainable separation and its unique setting, in units of
the spacing between the two adjacent collision settings. -/
theorem peak (n : ℕ) (F : Sweep (φ (cut g n)) (cut g n)) :
    let d := g.contact n-g.contact (n+1)
    62/125*d ≤ cut g n-g.contact (n+1) ∧ cut g n-g.contact (n+1) ≤ 63/125*d ∧
    (62/125*d)^2/4 ≤ minimum F.f ∧ minimum F.f ≤ (63/125*d)^2/4 := by
  have h : Before (atIndex n) (atIndex (n+1)) := Nat.lt_succ_self n
  have hh := halves g h
  have he := height g h F
  dsimp only at hh ⊢
  rw [nth_center g,nth_center g] at hh he
  rw [left g F (interlace g n).1.le le_rfl]
  exact ⟨hh.1,hh.2.1,he.2⟩

end Tidal.Shooting.Steps

end ThreeBody.Space
