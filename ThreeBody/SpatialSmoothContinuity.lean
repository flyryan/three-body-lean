module

public import ThreeBody.SpatialSmoothAccumulation

/-! # Continuity of the limiting derivative, also on a prescribed energy level -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

lemma continuous_response {f : ℝ → ℝ}
    (hh : ∀ᶠ a in 𝓝 k, HasStrictDerivAt f (deriv f a) a) :
    ContinuousAt (deriv f) k := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h₀ := Metric.tendsto_nhds.mp (strict.mp hh.self_of_nhds)
    (ε/2) (by positivity)
  have hp := (eventually_nhdsWithin_iff.mp h₀).eventually_nhds
  have hdiag : Tendsto (fun a => (a,a)) (𝓝 k) (𝓝 (k,k)) :=
    tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [hh,hdiag.eventually hp] with a ha h
  have hl := (strict.mp ha).dist (tendsto_const_nhds (x:=deriv f k))
  have hb : dist (deriv f a) (deriv f k) ≤ ε/2 := by
    apply le_of_tendsto hl
    have hc : ∀ᶠ p in off a, dist (quot f p) (deriv f k) < ε/2 :=
      eventually_nhdsWithin_iff.mpr h
    exact hc.mono fun _ h => h.le
  exact hb.trans_lt (half_lt_self he)

theorem continuous_slope (H : Curve φ) (hk : |k| < 1/100)
    (hv : ContDiffAt ℝ 1 φ k) : ContinuousAt (deriv (finalSpin φ)) k := by
  apply continuous_response
  filter_upwards [hv.eventually (by norm_num),(continuous_abs.tendsto k).eventually
    (gt_mem_nhds hk)] with a ha h
  exact derivative H h ha

lemma energy_rule {e : ℝ} (he : -(2/3) ≤ e) (hk : |k| < 1/100) :
    ContDiffAt ℝ 1 (Tilt.adjust e) k := by
  let f := fun x : ℝ => 3*(e+1+Tilt.external-x^2/4)
  have h : 1 < f k := by
    unfold f
    nlinarith only [he,Tilt.launch_cost,sq_lt_sq' (abs_lt.mp hk).1 (abs_lt.mp hk).2]
  have hp : 1 < √(f k) := by simpa using Real.sqrt_lt_sqrt zero_le_one h
  have hs : ContDiffAt ℝ 1 f k := by unfold f;fun_prop
  have hr := hs.sqrt (zero_lt_one.trans h).ne'
  apply hr.congr_of_eventuallyEq
  filter_upwards [hr.continuousAt.tendsto.eventually (lt_mem_nhds hp)] with x hx
  exact max_eq_right (le_of_lt hx)

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
