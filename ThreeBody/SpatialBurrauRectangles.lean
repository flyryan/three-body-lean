module

public import ThreeBody.SpatialBurrauPythagorean

/-! # From planar endpoint enclosures to permanent escape -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

/-- The eight closed intervals tested by the small planar program.
These hypotheses concern true positions and velocities at time 72. -/
structure Rectangles (P Z : Triple3) : Prop where
  x0 : pair P 0 ∈ Icc (-87/100:ℝ) (-85/100)
  x1 : pair P 1 ∈ Icc (12/100:ℝ) (14/100)
  x2 : pair P 2 = 0
  y0 : away P 0 ∈ Icc (10:ℝ) 11
  y1 : away P 1 ∈ Icc (31:ℝ) 32
  y2 : away P 2 = 0
  u0 : pair Z 0 ∈ Icc (-2:ℝ) (-198/100)
  u1 : pair Z 1 ∈ Icc (68/100:ℝ) (70/100)
  v0 : away Z 0 ∈ Icc (7/10:ℝ) (8/10)
  v1 : away Z 1 ∈ Icc (21/10:ℝ) (23/10)
  v2 : away Z 2 = 0

theorem Rectangles.exit (h : Rectangles P Z) : Newton.Burrau.Exit P Z := by
  have hp : Newton.Burrau.Position (pair P) (away P) :=
    ⟨h.x0,h.x1,by rw [h.x2]; norm_num,h.y0,h.y1,by rw [h.y2]; norm_num⟩
  have hv : Newton.Burrau.Velocity (pair Z) (away Z) :=
    ⟨h.u0,h.u1,h.v0.1,h.v1.1,by rw [h.v2]; norm_num⟩
  exact ⟨(Newton.Burrau.pair_control hp).1,(Newton.Burrau.pair_control hp).2,
    (Newton.Burrau.outer_control hp).1,Newton.Burrau.outward hp hv,Newton.Burrau.turning hp hv⟩

/-- Alternate interface. A separate finite integration must justify both
the clearance on the entire interval and the terminal rectangles. -/
theorem of_rectangles (H : MaximalFlight masses initial 0 D f)
    (ha : ∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Newton.Apart (f t) (1/2500))
    (hr : Rectangles (f 72) (deriv f 72)) :
    Ejection D f ∧ D = univ ∧
      (∀ t, Newton.Apart (f t) (1/2500)) ∧
      (∃ K : ℝ, ∀ t, ‖pair (f t)‖ ≤ K) ∧
      Tendsto (fun t => ‖away (f t)‖) atTop atTop := by
  have h := attach H (by rw [energy]; norm_num) ha hr.exit
  obtain ⟨hd,hc,_⟩ := two_tails H Horizon.ordinary_seven h
  exact ⟨h,hd,hc,bounded H Horizon.ordinary_seven h,h.tailBound.limit⟩

end Burrau

end ThreeBody.Space
