module

public import ThreeBody.SpaceFlyoutPeriCenters

/-! # When a prescribed limiting distance conceals one earlier collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
open Pass

def late (φ : ℝ → ℝ) (k : ℝ) := final.map φ k ^ 2 / 4

/-- The limiting distance of the trajectory aimed at a collision on pass n. -/
def exceptional (g : Curve φ) (n : ℕ) := late φ (g.contact n)

lemma late_eq (F : Sweep (φ k) k) : liminf (lengthAt F.f) atTop = late φ k :=
  final.distance_eq F

lemma late_value (F : Sweep (φ k) k) :
    Value (final.heat F) (target (φ k) k) (late φ k) (final.map φ k) :=
  (late_eq F) ▸ (show Value _ _ (liminf (lengthAt F.f) atTop) _ from final.value F)

variable (g : Curve φ)
include g

lemma final_zero : final.map φ g.tuned = 0 :=
  (final_center g) ▸ final.center_zero g

lemma final_positive (hk : |k| ≤ 1/100) (ht : g.tuned < k) :
    0 < final.map φ k := by
  have hm := final.strict g (abs_le.mp g.result.1) (abs_le.mp hk) ht
  rwa [final_zero g] at hm

lemma late_strict (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100)
    (ht : g.tuned < k) (hu : k < l) : late φ k < late φ l := by
  have hv := final.strict g (abs_le.mp hk) (abs_le.mp hl) hu
  have he := final_positive g hk ht
  unfold late
  nlinarith only [hv,he]

lemma late_injective (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100)
    (ht : g.tuned < k) (hu : g.tuned < l) (he : late φ k = late φ l) : k = l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim ((late_strict g hk hl ht h).ne he)
  · exact h
  exact False.elim ((late_strict g hl hk hu h).ne he.symm)

theorem positive (n : ℕ) : 0 < exceptional g n := by
  have hu := final_positive g (g.index n).1 (g.above n)
  unfold exceptional late
  positivity

theorem ordered : StrictAnti (exceptional g) := fun n m h =>
  late_strict g (g.index m).1 (g.index n).1 (g.above m) (g.ordered h)

theorem small (n : ℕ) : exceptional g n < 1/10^10 := by
  have h := (final.slope g (g.index n).1 g.result.1 (g.above n).le).2
  rw [final_zero g] at h
  have hg := g.chosen (Classical.choice (g.pull g.result.1))
  have ht := abs_le.mp hg.tiny_k
  have hq : final.map φ (g.contact n) ≤ 1/100000 :=
    by linarith only [h,g.negative n,ht.1]
  have hv := pow_le_pow_left₀ (final_positive g (g.index n).1 (g.above n)).le hq 2
  unfold exceptional late
  linarith only [hv]

theorem upper_collision (F : Sweep (φ k) k) (ht : g.tuned < k) (n : ℕ) :
    lengthAt F.f (F.date n) = 0 ↔ liminf (lengthAt F.f) atTop = exceptional g n := by
  have he : (atIndex n).distance F = 0 ↔ k = g.contact n := by
    rw [Pass.at_zero _ g,Pass.nth_center]
  rw [late_eq F]
  change (atIndex n).distance F = 0 ↔ _
  rw [he]
  exact ⟨fun h => by rw [h];rfl,fun h =>
    late_injective g F.trial.small (g.index n).1 ht (g.above n) h⟩

theorem upper_safe (F : Sweep (φ k) k) (ht : g.tuned < k) :
    (∀ t ≥ 0, Sundman.ordinary (F.f t)) ↔
      liminf (lengthAt F.f) atTop ∉ range (exceptional g) := by
  rw [g.never (g.catalog F),late_eq F]
  have he : k ∈ range g.contact ↔ late φ k ∈ range (exceptional g) := by
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n,congrArg (late φ) hn⟩
    rintro ⟨n,hn⟩
    exact ⟨n,late_injective g (g.index n).1 F.trial.small (g.above n) ht hn⟩
  exact not_congr he

end Tidal.Shooting.Depth

end ThreeBody.Space
