module

public import ThreeBody.SpaceFlyoutSecant

/-! # Equivalence with a definition involving positions alone -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

/-- A complete tail with a uniformly separated, bounded binary and a
linearly escaping third body. The definition uses only physical positions. -/
def Hyperbolic (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ T a B c : ℝ, Annulus f D T a B ∧ 0 < c ∧ ∀ t ≥ T, c*t ≤ rho M f t

def slope (M : Masses) := 3/2*√(2*gravity M)

lemma slope_pos (M : Masses) : 0 < slope M :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by norm_num) (positive_gravity M)))

lemma slope_sq (M : Masses) : slope M ^ 2 = 9/2*gravity M := by
  rw [slope,mul_pow,Real.sq_sqrt (mul_pos (by norm_num) (positive_gravity M)).le]
  ring

/-- Only the binary annulus is assumed on a ray. A single interval of
growth faster than the parabolic law suffices. -/
def Surge (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ T a B s t : ℝ, Annulus f D T a B ∧ T ≤ s ∧ s < t ∧
    height (gap M f B s) + slope M*(t-s) < height (gap M f B t)

lemma Hyperbolic.surge (h : Hyperbolic M D f) : Surge M D f := by
  obtain ⟨T,a,B,c,ha,hc,hg⟩ := h
  let K := 2*(slope M+1)/c
  have hK : 0 < K := by have := slope_pos M; unfold K; positivity
  have he : Tendsto (fun t : ℝ => c*t) atTop atTop := tendsto_id.const_mul_atTop hc
  obtain ⟨t,ht,hx,hy,hz,hq⟩ := ((eventually_gt_atTop T).and
    ((eventually_gt_atTop (height (gap M f B T)-slope M*T)).and
    ((he.eventually (eventually_ge_atTop (2*B))).and
    ((he.eventually (eventually_ge_atTop (K^2+B))).and
      (eventually_ge_atTop (0:ℝ)))))).exists
  have hm := hg t ht.le
  have hu : c*t/2 ≤ gap M f B t := by unfold gap; linarith only [hm,hy]
  have hw : K ≤ √(gap M f B t) := by
    apply Real.le_sqrt_of_sq_le
    unfold gap
    linarith only [hm,hz]
  have h₁ := mul_le_mul hu hw hK.le ((by positivity : 0 ≤ c*t/2).trans hu)
  have h₂ : c*t/2*K = (slope M+1)*t := by unfold K; field_simp
  rw [h₂] at h₁
  refine ⟨T,a,B,T,t,ha,le_rfl,ht,?_⟩
  change height (gap M f B T) + _ < gap M f B t * √(gap M f B t)
  linarith only [h₁,hx]

lemma Annulus.breakout (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
    (hs : T ≤ s) (ht : s < t)
    (hg : height (gap M f B s) + slope M*(t-s) < height (gap M f B t)) :
    ∃ u ∈ Ioo s t, Breakout M f B u := by
  obtain ⟨u,hu,hd,hw,hk⟩ := fast_secant (p:=gap M f B) (q:=velocity M f)
    (fun _ hx => (h.continuous H (hs.trans hx.1)).continuousWithinAt) ht
    (fun _ hx he => h.rate H (hs.trans hx.1.le) he)
    (mul_pos (by norm_num) (positive_gravity M)) hg
  exact ⟨u,hu,hd,hw,hk⟩

theorem Surge.eventually (h : Surge M D f) (H : MaximalFlight M Q V D f) :
    ∀ᶠ t in atTop, t ∈ D ∧ Test M (f t) (deriv f t) := by
  obtain ⟨T,a,B,s,t,ha,hs,ht,hg⟩ := h
  obtain ⟨u,hu,hr⟩ := ha.breakout H hs ht hg
  obtain ⟨v,hv⟩ := hr.outgoing ha H (hs.trans hu.1.le)
  filter_upwards [eventually_ge_atTop T, ha.eventual_guard H hv] with w hw hq
  exact ⟨ha.domain hw,test_iff_guard.mpr hq⟩

theorem future_hyperbolic {k : Bounds M} (h : k.Future f D T) : Hyperbolic M D f := by
  refine ⟨max T (2*T),k.minimum,k.L,k.v/2,?_,div_pos k.pace (by norm_num),?_⟩
  · refine ⟨k.lower,fun _ ht => h.domain ((le_max_left ..).trans ht),fun t ht => ?_⟩
    have hb := h.pair_bounds t ((le_max_left ..).trans ht)
    exact ⟨hb.1.le,hb.2.le⟩
  intro t ht
  obtain ⟨hu,hw⟩ := max_le_iff.mp ht
  unfold rho
  linarith only [h.distance t hu,norm_nonneg (Flyout.offset M (f T)),
    mul_le_mul_of_nonneg_left hw k.pace.le]

theorem Test.hyperbolic (h : Test M (f t) (deriv f t)) (ht : t ∈ D)
    (H : MaximalFlight M Q V D f) : Hyperbolic M D f := by
  obtain ⟨b,hb⟩ := h.future ht H
  exact future_hyperbolic hb

end Detection

end Tidal

end ThreeBody.Space
