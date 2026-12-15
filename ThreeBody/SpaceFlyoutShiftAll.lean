module

public import ThreeBody.SpaceFlyoutShiftContinuity

/-! # A finite certificate of the true final angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
open Wave.Sparse Wave.Numerical

/-- No assumption that the trial misses a collision or that its limiting spin
vanishes. The error cost is identical to the cost in the tuned problem. -/
theorem approximation {C : Config} {P : Series} {d : ℚ}
    (hp0 : 1 ≤ p) (hp : C.speed.Allows p) (hv : verify C P = some d) (hk : |k| ≤ 1/100000) :
    |forecast P p k - target p k| ≤ (tailCost C d:ℝ) := by
  have hc := verify_sound hp hv
  apply extend_bound hp0 (((forecast_continuous hp0 P).sub (target_continuous hp0)).abs)
    _ hk
  intro y D f g
  exact (Remainder.launch hc g).trans (cost hp hc.order hc.nonneg)

def delta (f : Wave.Numerical.Formula) (p k : ℝ) :=
  (frequency k)⁻¹ * (f.poly.val (realState p k)).re

theorem proposal_ok {C : Config} {v : Wave.Numerical.Formula} (hp0 : 1 ≤ p) (hp : C.speed.Allows p)
    (hk : |k| ≤ 1/100000) (hv : proposal C = some v) :
    |k + delta v p k - target p k| ≤ (v.price:ℝ) := by
  obtain ⟨⟨P,d⟩,hs,rfl⟩ := Option.map_eq_some_iff.mp hv
  simp only [delta,compress_eq]
  exact approximation hp0 hp (Propose.solved hs) hk

/-- One polynomial certificate can separate two launches even when either has
a finite binary contact. Here the estimated spin difference is directly observable
from the launch parameters and the formula. -/
theorem secant {C : Config} {P : Series} {d : ℚ}
    (hp0 : 1 ≤ p) (hp : C.speed.Allows p) (hv : verify C P = some d)
    (hk : |k| ≤ 1/100000) (ht : |t| ≤ 1/100000) :
    |(forecast P p k - forecast P p t) - (target p k - target p t)| ≤
      2*(tailCost C d:ℝ) := by
  have ha := abs_le.mp (approximation hp0 hp hv hk)
  have hb := abs_le.mp (approximation hp0 hp hv ht)
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

end Tidal.Shooting.Shift

end ThreeBody.Space
