module

public import ThreeBody.SpaceFlyoutPreciseCompute

/-! # Certified distance and candidate list under velocity rounding -/
@[expose] public section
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
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
open _root_.ThreeBody.Space.Tidal.Shooting.Steps
namespace Lookup
variable {X Δ : ℚ} {τ : ℕ → ℝ}
lemma perturb (h : |k-X| ≤ (Δ:ℝ)) (n : ℕ) : |score k n-score X n| ≤ (Δ:ℝ) := by
  unfold score
  apply (abs_abs_sub_abs_le _ _).trans
  rw [sub_sub_sub_cancel_right]
  exact h

lemma stable_score (h : |k-X| ≤ (Δ:ℝ)) (G : Diagram k f τ) :
    |2*√(minimum f) - score X (candidate X)| ≤ margin+(Δ:ℝ) := by
  obtain ⟨i,hi⟩ := best_exists k
  have h₁ := abs_le.mp (G.forecast i hi)
  have h₂ := abs_le.mp (perturb h i)
  have h₃ := abs_le.mp (perturb h (candidate X))
  have ha := candidate_ok X
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hi.2 _ ha.1,ha.2 _ hi.1]

theorem enclosure (h : |k-X| ≤ (Δ:ℝ)) (G : Diagram k f τ) :
    minimum f ∈ Icc ((issue X Δ).lo:ℝ) ((issue X Δ).hi:ℝ) := by
  have ha := abs_le.mp (stable_score h G)
  obtain ⟨t,_,ht⟩ := G.attained
  have he : 0 ≤ minimum f := ht ▸ norm_nonneg _
  have hl : max 0 (score X (candidate X)-(margin+Δ)) ≤ 2*√(minimum f) :=
    max_le (by positivity) (by linarith only [ha.1])
  have hu : 2*√(minimum f) ≤ score X (candidate X)+(margin+Δ) := by linarith only [ha.2]
  have hl' := pow_le_pow_left₀ (le_max_left _ _) hl 2
  have hu' := pow_le_pow_left₀ (by positivity) hu 2
  rw [lo_ok,hi_ok]
  constructor <;> linarith only [hl',hu',Real.sq_sqrt he]

theorem candidates (h : |k-X| ≤ (Δ:ℝ)) (G : Diagram k f τ) (ht : Hit f t) :
    ∃ n ∈ (issue X Δ).passes, t = τ n ∧
      t ∈ Icc ((dates n).1:ℝ) ((dates n).2:ℝ) := by
  obtain ⟨n,hn,rfl,hg⟩ := G.list t ht
  refine ⟨n,passes_ok.mpr ⟨hn,?_⟩,rfl,?_⟩
  · have h₁ := (abs_le.mp (perturb h n)).1
    have h₂ := (abs_le.mp (perturb h (candidate X))).2
    linarith only [h₁,h₂,hg _ (candidate_ok X).1]
  rw [(dates_ok n).1,(dates_ok n).2]
  exact G.dates n

end Lookup

end Tidal.Shooting.Precise

end ThreeBody.Space
