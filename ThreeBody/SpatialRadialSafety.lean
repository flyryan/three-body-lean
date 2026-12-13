module

public import ThreeBody.SpatialRadialFloor

/-! # A negative-energy forecast guarantee in both time directions -/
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

def oriented (T r : ℝ) := if 0 ≤ T then r else -r

lemma signed (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e)
    (hd : |T| < duration ell (inertia M (z 0)) (oriented T (radial (z 0)))) :
    Floor M e z T (lower ell (inertia M (z 0)) (oriented T (radial (z 0))) |T|) := by
  intro t ht
  rcases le_or_gt 0 T with h|h
  · simp only [oriented, h, abs_of_nonneg h] at hd ⊢
    rw [min_eq_left h, max_eq_right h] at ht
    exact ahead H hl he (H.increasing.le_iff_le.mp (by rw [clock_zero]; exact ht.1)) ht.2 hd
  simp only [oriented, h.not_ge,abs_of_neg h] at hd ⊢
  rw [min_eq_right h.le,max_eq_left h.le] at ht
  have hv : t ≤ 0 := H.increasing.le_iff_le.mp (by rw [clock_zero]; exact ht.2)
  have hc : clock M e (rewind z) (-t) ≤ -T := by
    rw [clock_rewind, neg_neg]
    exact neg_le_neg ht.1
  have hm (p : Phase) : inertia M (rev p) = inertia M p := rfl
  have h' := ahead H.past hl he (neg_nonneg.mpr hv) hc
  simp only [rewind,neg_zero,neg_neg,hm,radial_reverse] at h'
  exact h' hd

/-- Only masses, positions, velocities and the sign of the requested time enter. -/
def deadline (M : Masses) (X V : Triple3) (T : ℝ) :=
  duration (√(-2 * M.energyOf X V)) (M.spread X) (oriented T (M.relative X V))

def margin (M : Masses) (X V : Triple3) (T : ℝ) :=
  lower (√(-2 * M.energyOf X V)) (M.spread X) (oriented T (M.relative X V)) |T|

theorem safe (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (ht : |T| < deadline M X V T) : Safe M X V T (margin M X V T) := by
  have hp : 0 < -2 * M.energyOf X V := by linarith only [he]
  have hl := Real.sqrt_pos.mpr hp
  refine ⟨lower_pos hl ?_ ht,fun z hz => ?_⟩
  · obtain ⟨w,hw⟩ := start M X V hx
    rw [← inertia_start hw]
    exact inertia_pos hw.motion _
  · unfold margin
    unfold deadline at ht
    rw [← inertia_start hz,← radial_start hz] at ht ⊢
    exact signed hz.motion hl (Real.sq_sqrt hp.le) ht

theorem reachable (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (H : MaximalFlight M X V D f) (ht : |T| < deadline M X V T) : T ∈ D :=
  (safe hx he ht).reached hx H

end RadialTime

end Horizon

end ThreeBody.Space
