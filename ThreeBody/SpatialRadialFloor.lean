module

public import ThreeBody.SpatialRadialClock

/-! # An explicit size guarantee before the radial deadline -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

/-- A lower bound on the moment of inertia using any lower estimate S
of the radial deadline and a target T strictly earlier than S. -/
def buffer (ell S T : ℝ) := ((S-T) / (π/2) * ell)^2

lemma buffer_pos (hl : 0 < ell) (h : T < S) : 0 < buffer ell S T := by
  unfold buffer
  have := sub_pos.mpr h
  positivity

lemma buffer_le (hl : 0 < ell) (h : T < S) (hi : 0 < I) (hr : r ≤ 0)
    (hc : S ≤ T + duration ell I r) : buffer ell S T ≤ I := by
  have hv : (S-T) / (π/2) * ell ≤ √I := by
    rw [← le_div_iff₀ hl,div_le_iff₀ (by positivity : (0:ℝ) < π/2)]
    linarith only [hc,duration_le hl hi hr]
  have hp := sub_pos.mpr h
  exact (pow_le_pow_left₀ (by positivity) hv 2).trans_eq (Real.sq_sqrt hi.le)

theorem after (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e)
    (hs : 0 ≤ s) (ht : s ≤ t) (hc : clock M e z t ≤ T)
    (hd : S ≤ forecast M e ell z s) (h : T < S) :
    min (inertia M (z s)) (buffer ell S T) ≤ inertia M (z t) := by
  apply prevent_dip H ht hs (min_le_left _ _)
  intro u hu hr
  refine (min_le_right _ _).trans (buffer_le hl h (inertia_pos H u) hr ?_)
  exact (hd.trans (forecast_mono H hl he hs hu.1)).trans
    (add_le_add_left ((H.increasing.monotone hu.2).trans hc) _)

def lower (ell I r T : ℝ) := min I (buffer ell (duration ell I r) T)

lemma lower_pos (hl : 0 < ell) (hi : 0 < I) (h : T < duration ell I r) :
    0 < lower ell I r T := lt_min hi (buffer_pos hl h)

theorem ahead (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e)
    (ht : 0 ≤ t) (hc : clock M e z t ≤ T)
    (hd : T < duration ell (inertia M (z 0)) (radial (z 0))) :
    lower ell (inertia M (z 0)) (radial (z 0)) T ≤ inertia M (z t) :=
  after H hl he le_rfl ht hc (comparison H hl he le_rfl) hd

end RadialTime

end Horizon

end ThreeBody.Space
