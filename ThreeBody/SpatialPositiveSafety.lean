module

public import ThreeBody.SpatialPositiveSigned
public import ThreeBody.SpatialInputFloor

/-! # The spatial solver can use either lower bound in both time directions -/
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

theorem guarded (H : Run M e z) (he : 0 ≤ e)
    (hb : (min 0 (signedRate T (radial (z 0))))^2 < b)
    (hg : b ≤ guard e (kappa M) (inertia M (z 0))) :
    Floor M e z T (reserve (inertia M (z 0)) (min 0 (signedRate T (radial (z 0)))) b) := by
  intro t ht
  rcases le_or_gt 0 T with h|h
  · simp only [signedRate,h,ite_true] at hb ⊢
    rw [min_eq_left h, max_eq_right h] at ht
    exact protected_size H he (H.increasing.le_iff_le.mp (by rw [clock_zero]; exact ht.1)) hb hg
  simp only [signedRate,h.not_ge,ite_false] at hb ⊢
  rw [min_eq_right h.le,max_eq_left h.le] at ht
  have hv : t ≤ 0 := H.increasing.le_iff_le.mp (by rw [clock_zero]; exact ht.2)
  have hm (p : Phase) : inertia M (rev p) = inertia M p := rfl
  have h' := protected_size (b := b) H.past he (neg_nonneg.mpr hv)
  simp only [rewind,neg_zero,neg_neg,hm,radial_reverse] at h'
  exact h' hb hg

/-- A direction-specific deficit suffices to guarantee every target
time on that side of the starting instant. -/
theorem guard_safe (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hb : (min 0 (signedRate T (M.relative X V₀)))^2 < b)
    (hg : b ≤ guard (M.energyOf X V₀) (kappa M) (M.spread X)) :
    Safe M X V₀ T (reserve (M.spread X) (min 0 (signedRate T (M.relative X V₀))) b) := by
  refine ⟨reserve_pos (Sundman.size_pos M hx) hb,fun z hz => ?_⟩
  rw [←inertia_start hz] at hg ⊢
  rw [←radial_start hz] at hb ⊢
  exact guarded hz.motion he hb hg

theorem clock_safe (hx : Sundman.ordinary X)
    (ha : 0 ≤ a) (hle : a ≤ M.energyOf X V₀) (hr : signedRate T (M.relative X V₀) < 0)
    (hk : 2*a*M.spread X < M.relative X V₀^2)
    (hs : |T| < initialLower n a (M.spread X) (-signedRate T (M.relative X V₀))) :
    Safe M X V₀ T (remainingFloor (M.spread X)
      (initialLower n a (M.spread X) (-signedRate T (M.relative X V₀))) |T|) := by
  refine ⟨remaining_pos (Sundman.size_pos M hx) (abs_nonneg _) hs,fun z hz => ?_⟩
  rw [←inertia_start hz] at hk hs ⊢
  rw [←radial_start hz] at hr hk hs ⊢
  exact signed hz.motion ha hle hr hk hs

end PositiveTime

end Horizon

end ThreeBody.Space
