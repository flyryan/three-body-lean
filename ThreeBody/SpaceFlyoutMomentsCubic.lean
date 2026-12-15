module

public import ThreeBody.SpaceFlyoutMomentsQuadratic

/-! # A nonasymptotic cubic law on the full near critical strip -/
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
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
open Tidal.Shooting.Steps
variable {g : Curve φ}

namespace Across
variable (H : Across g k n) (S : Sweep (φ k) k)
include H

theorem cubic : minimum S.f ≤ 31/20*(φ k*(k-g.tuned))^3 := by
  have hw := span_pos S.trial.fast (S.date_pos n).le
  apply le_of_mul_le_mul_left _ (pow_pos hw 6)
  apply (H.deepest S).trans
  have hh := pow_le_pow_left₀ (by norm_num) (H.location S).1 3
  linarith only [hh]

theorem peak (he : k ∈ range (cut g)) :
    6/5*(φ k*(k-g.tuned))^3 ≤ minimum S.f := by
  have hw := span_pos S.trial.fast (S.date_pos n).le
  have hx := mul_pos (zero_lt_one.trans_le S.trial.fast) (sub_pos.mpr H.right)
  apply le_of_mul_le_mul_left _ (pow_pos hw 6)
  apply le_trans _ (H.shared S he)
  have hh := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hx.le) (H.location S).2 3
  linarith only [hh]

end Across

/-- A flight with this description has an attained closest passage.
Both the time bound and the upper estimate include actual contact.
The matching lower estimate applies at transitions with two closest times. -/
structure ClosePass (g : Curve φ) (k : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  attained : ∃ t, Hit f t
  time : ∀ t, Hit f t →
    202 ≤ t ∧ scale (φ k) (t-1571/1000)*(k-g.tuned) ≤ 4622/10000 ∧
    4463/10000 < scale (φ k) (t+1571/1000)*(k-g.tuned)
  cubic : minimum f ≤ 31/20*(φ k*(k-g.tuned))^3
  lower : (∃ s t, s < t ∧ Hit f s ∧ Hit f t) → 6/5*(φ k*(k-g.tuned))^3 ≤ minimum f
  record : ∃ τ n, Report g k D f τ ∧ Across g k n ∧
    (∀ i : ℕ, τ i ∈ Icc (1570785/1000000*((i:ℝ)+1/2)) (1570808/1000000*((i:ℝ)+1/2))) ∧
    (∀ i : ℕ, τ (i+1)-τ i ∈ Icc (1570785/1000000) (1570808/1000000)) ∧
    (∀ t, Hit f t → t = τ n ∨ t = τ (n+1))

namespace Fine
variable (H : Fine g k)
include H

theorem complete (S : Sweep (φ k) k) : ClosePass g k S.D S.f := by
  obtain ⟨n,h⟩ := H.crossing
  have r := report g S
  exact ⟨r.attained.mpr H.right,fun _ => h.time S,h.cubic S,
    fun he => h.peak S (r.twice.mp he),
    ⟨S.date,n,r,h,calendar S H.small,period S H.small,fun _ => h.closest S⟩⟩

theorem solve : ∃ D f, MaximalFlight mass initial (Tilt.velocity (φ k) k) D f ∧
    ClosePass g k D f := by
  obtain ⟨S⟩ := g.pull H.allowed
  exact ⟨_,_,S.trial.run,H.complete S⟩

theorem any (H₀ : MaximalFlight mass initial (Tilt.velocity (φ k) k) D f) :
    ClosePass g k D f := by
  obtain ⟨S,rfl,rfl⟩ := from_launch g H.allowed H₀
  exact H.complete S

end Fine

end Tidal.Shooting.Moments

end ThreeBody.Space
