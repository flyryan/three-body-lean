module

public import ThreeBody.SpatialPositiveFloor

/-! # A rational clock for observations forward and backward in time -/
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

/-- Any certified lower energy estimate suffices. This lets the
implemented test use rational bounds even at irrational energies. -/
lemma fitted_lower (ha : 0 ≤ a) (hi : 0 < I) (hr : r < 0) (hk : 0 < effective a I r)
    (n : ℕ) :
    Sundman.RadialSeries.lower n a (effective a I r) I = initialLower n a I (-r) := by
  have hx := sqrt_pos.mpr hi
  have hw := weight_effective ha hk hi hr.le rfl
  rw [Sundman.RadialSeries.lower,scale_eq ha hk hx,fraction_eq ha hk hx,hw,sq_sqrt hi.le]
  rfl

theorem ahead (H : Run M e z) (ha : 0 ≤ a) (hle : a ≤ e)
    (hr : radial (z 0) < 0) (hk : 2*a*inertia M (z 0) < radial (z 0)^2)
    (ht : 0 ≤ t) (hT : clock M e z t ≤ T)
    (hs : T < initialLower n a (inertia M (z 0)) (-radial (z 0))) :
    remainingFloor (inertia M (z 0)) (initialLower n a (inertia M (z 0)) (-radial (z 0))) T
      ≤ inertia M (z t) := by
  have hi := inertia_pos H 0
  have hp : 0 < effective a (inertia M (z 0)) (radial (z 0)) :=
    div_pos (sub_pos.mpr hk) (by positivity)
  rw [← fitted_lower ha hi hr hp] at hs ⊢
  exact clock_floor H ha hle hp le_rfl ht hT hs

def signedRate (T r : ℝ) := if 0 ≤ T then r else -r

theorem signed (H : Run M e z) (ha : 0 ≤ a) (hle : a ≤ e)
    (hr : signedRate T (radial (z 0)) < 0) (hk : 2*a*inertia M (z 0) < radial (z 0)^2)
    (hs : |T| < initialLower n a (inertia M (z 0)) (-signedRate T (radial (z 0)))) :
    Floor M e z T (remainingFloor (inertia M (z 0))
      (initialLower n a (inertia M (z 0)) (-signedRate T (radial (z 0)))) |T|) := by
  intro t ht
  rcases le_or_gt 0 T with h|h
  · simp only [signedRate,h,ite_true, abs_of_nonneg h] at hr hs ⊢
    rw [min_eq_left h, max_eq_right h] at ht
    exact ahead H ha hle hr hk (H.increasing.le_iff_le.mp (by rw [clock_zero]; exact ht.1)) ht.2 hs
  simp only [signedRate, h.not_ge,ite_false,abs_of_neg h] at hr hs ⊢
  rw [min_eq_right h.le,max_eq_left h.le] at ht
  have hv : t ≤ 0 := H.increasing.le_iff_le.mp (by rw [clock_zero]; exact ht.2)
  have hc : clock M e (rewind z) (-t) ≤ -T := by
    rw [clock_rewind, neg_neg]
    exact neg_le_neg ht.1
  have hm (p : Phase) : inertia M (rev p) = inertia M p := rfl
  have h' := ahead (n := n) (t := -t) (T := -T) H.past ha hle
  simp only [rewind,neg_zero,neg_neg,hm,radial_reverse,neg_sq] at h'
  simp only [neg_neg] at hs ⊢
  exact h' hr hk (neg_nonneg.mpr hv) hc hs

end PositiveTime

end Horizon

end ThreeBody.Space
