module

public import ThreeBody.SpatialPositivePath

/-! # A physical incoming flight on the entire interval before impact -/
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

variable (he : 0 ≤ M.energyOf X V₀) (hx : Sundman.ordinary X)
  (ha : RadialTime.Aligned M X V₀)

include he hx ha

theorem laws (ht : t < T) :
    Physical M (M.energyOf X V₀) (position M X V₀ T) t := by
  have ho := position_ordinary he hx ht
  have hd := position_rate he hx ht
  have hg : deriv (position M X V₀ T) =ᶠ[𝓝 t] velocityAt M X V₀ T := by
    filter_upwards [Iio_mem_nhds ht] with s hs using (position_rate he hx hs).deriv
  have hw := (ordinary_edges _).mp ho
  refine ⟨Sundman.size_pos _ ho,hd.continuousAt,(M.center_deriv hd).differentiableAt,?_,?_,?_,?_⟩
  · intro _
    rw [hd.deriv]
    exact ⟨energy_eq he hx ht,hd.differentiableAt,
      (velocity_rate he hx ha ht).congr_of_eventuallyEq hg⟩
  · exact fun h => (hw.1 (sub_eq_zero.mpr h.symm)).elim
  · exact fun h => (hw.2.1 (sub_eq_zero.mpr h.symm)).elim
  exact fun h => (hw.2.2 (sub_eq_zero.mpr h.symm)).elim

variable (hd : M.relative X V₀ < 0)
include hd

theorem flight :
    Flight M (M.energyOf X V₀) (Iio (firstTime M X V₀)) (position M X V₀ (firstTime M X V₀)) :=
  ⟨isOpen_Iio,isPreconnected_Iio,first_pos hx he hd (inwards hx ha),fun _ ht => laws he hx ha ht⟩

theorem initial :
    position M X V₀ (firstTime M X V₀) 0 = X ∧
    HasDerivAt (position M X V₀ (firstTime M X V₀)) V₀ 0 := by
  have hi := Sundman.size_pos M hx
  have hp := Real.sqrt_pos.mpr hi
  have hr : radiusIn (M.energyOf X V₀) (strength M X) (firstTime M X V₀) 0 = √(M.spread X) := by
    rw [radiusIn,sub_zero,first_integral hx he hd ha,distance_eq he (strength_pos M hx) hp.le]
  constructor
  · rw [position,hr,div_self hp.ne',one_smul,zero_smul,add_zero,restore]
  have hv : velocityAt M X V₀ (firstTime M X V₀) 0 = V₀ := by
    rw [velocityAt,speedIn,hr,relative_speed hx he hd ha,div_div,
      ← pow_two,Real.sq_sqrt hi.le,← ha.1,restore]
  simpa only [hv] using position_rate he hx (first_pos hx he hd (inwards hx ha))

theorem whole (H : MaximalFlight M X V₀ D f) :
    Iio (firstTime M X V₀) ⊆ D ∧
    EqOn f (position M X V₀ (firstTime M X V₀)) (Iio (firstTime M X V₀)) :=
  H.longest _ _ _ (flight he hx ha hd) (initial he hx ha hd).1 (initial he hx ha hd).2

end PositiveTime

end Horizon

end ThreeBody.Space
