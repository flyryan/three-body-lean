module

public import ThreeBody.SpatialPositiveScale

/-! # A finite remaining time bound along inward motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

namespace PositiveTime
open ThreeBody.Sundman.RadialSeries
open ThreeBody.Sundman (kappa kappa_pos)

variable {I J : ℝ} {n : ℕ} {X V₀ : Triple3} {D : Set ℝ} {f : ℝ → Triple3}

theorem descending_lower (H : Run M e z) (he : 0 ≤ e)
    (hk : a ≤ e) (hs : 0 ≤ s) (hst : s ≤ t) (hr : radial (z t) ≤ 0) :
    effective a (inertia M (z t)) (radial (z t)) ≤
      effective a (inertia M (z s)) (radial (z s)) := by
  have shift (u : ℝ) : effective a (inertia M (z u)) (radial (z u)) =
      effective e (inertia M (z u)) (radial (z u)) + (e-a)*√(inertia M (z u)) := by
    have hi := inertia_pos H u
    have hp := sqrt_pos.mpr hi
    unfold effective
    field_simp
    nlinarith only [congrArg (fun x => 2*(e-a)*x) (sq_sqrt hi.le)]
  rw [shift,shift]
  exact add_le_add (descending H he hs hst hr)
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (fall H he hs hst hr)) (sub_nonneg.mpr hk))

/-- The part of a finite predicted fall time that remains at a
later instant, updated using the original radial coefficient. -/
theorem lower_clock (H : Run M e z) (ha : 0 ≤ a) (hle : a ≤ e) (hk : 0 < k)
    (hk₀ : effective a (inertia M (z 0)) (radial (z 0)) ≤ k)
    (ht : 0 ≤ t) (hr : radial (z t) ≤ 0) (n : ℕ) :
    Sundman.RadialSeries.lower n a k (inertia M (z 0)) ≤
      clock M e z t + Sundman.RadialSeries.lower n a k (inertia M (z t)) := by
  have he := ha.trans hle
  let f := fun u => clock M e z u + Sundman.RadialSeries.lower n a k (inertia M (z u))
  have hf : Continuous f :=
    H.clock_cont.add ((lower_cont ha hk n).comp ((inertia_cont M).comp H.full.cont))
  have hh : f 0 ≤ f t := by
    apply (H.pieces t).compare le_rfl le_rfl ht hf.continuousOn
    intro u hu hc
    have h₀ := (outward H he hu.1.le hu.2.le).trans hr
    have hu' := (descending_lower H he hle le_rfl hu.1.le h₀).trans hk₀
    have hi := inertia_pos H u
    have hd := H.inertia_rate hc
    rw [mul_assoc] at hd
    exact lower_rate (I := fun v => inertia M (z v)) (t := u) ha hk hi hd
      (H.clock_deriv u) (tick_nn _ _ _) (lower_test ha hk hi hu') n
  simpa only [f,clock_zero,zero_add] using hh

def remainingFloor (I D T : ℝ) := I*((D-T)/D)^2

lemma remaining_pos (hi : 0 < I) (ht : 0 ≤ T) (hs : T < S) :
    0 < remainingFloor I S T := by
  have hp := ht.trans_lt hs
  have h₀ := sub_pos.mpr hs
  unfold remainingFloor
  positivity

lemma remaining_le (hi : 0 < I) (ht : 0 ≤ T) (hs : T < S) :
    remainingFloor I S T ≤ I := by
  have hp := ht.trans_lt hs
  have hq := div_nonneg (sub_nonneg.mpr hs.le) hp.le
  exact mul_le_of_le_one_right hi.le
    (pow_le_one₀ hq ((div_le_one hp).mpr (sub_le_self _ ht)))

end PositiveTime

end Horizon

end ThreeBody.Space
