module

public import ThreeBody.SpatialPositiveLevel

/-! # Deciding when there is too little inward speed for collapse -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

open Horizon Horizon.PositiveTime
open Sundman (kappa)

/-- Test for a speed deficit in the requested direction of time.
An outward initial velocity needs no further speed comparison. -/
def lacksSpeed (p : Parameters) (Q V : Triple 3) (T : ℚ) : Bool :=
  decide (p.energy Q V ≠ .lt ∧
    p.speedLevel Q V ((min 0 (directed T (p.relative Q V)))^2) = .gt)

theorem lacksSpeed_iff (h : Sundman.ordinary (embed Q)) :
    p.lacksSpeed Q V T = true ↔
    0 ≤ p.real.energyOf (embed Q) (embed V) ∧
    (min 0 (signedRate T (p.real.relative (embed Q) (embed V))))^2 <
      Horizon.PositiveTime.guard (p.real.energyOf (embed Q) (embed V)) (kappa p.real)
        (p.real.spread (embed Q)) := by
  rw [lacksSpeed,decide_eq_true_eq,p.nonnegative_iff V h,(p.level_spec V _ h).1]
  simp only [Rat.cast_pow,Rat.cast_min,Rat.cast_zero,directed_cast,relative_cast]

theorem lacksSpeed_reaches (h : Sundman.ordinary (embed Q))
    (ht : p.lacksSpeed Q V T = true) {D : Set ℝ} {F : ℝ → Triple3}
    (H : MaximalFlight p.real (embed Q) (embed V) D F) :
    (T:ℝ) ∈ D := by
  obtain ⟨he,hg⟩ := (lacksSpeed_iff h).mp ht
  exact (guard_safe h he hg le_rfl).reached h H

theorem lacksSpeed_all (h : Sundman.ordinary (embed Q))
    (ht : p.lacksSpeed Q V 0 = true) {D : Set ℝ} {F : ℝ → Triple3}
    (H : MaximalFlight p.real (embed Q) (embed V) D F) : Ici 0 ⊆ D := by
  intro t ht'
  obtain ⟨he,hg⟩ := (lacksSpeed_iff h).mp ht
  have hr : (0:ℝ) ≤ t := ht'
  simp only [Rat.cast_zero] at hg
  have hs : signedRate t (p.real.relative (embed Q) (embed V)) =
      signedRate 0 (p.real.relative (embed Q) (embed V)) := by simp [signedRate,hr]
  rw [← hs] at hg
  exact (guard_safe h he hg le_rfl).reached h H

end ThreeBody.Exact.Parameters
