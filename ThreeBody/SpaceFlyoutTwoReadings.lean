module

public import ThreeBody.SpaceFlyoutLongest

/-! # Escape recognition from two unlabeled size measurements -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- The limit-order coefficient is explicit, and the initial diameter
can be measured at any instant of the physical domain. -/
def Overshoot (M : Masses) (L : ℝ) (f : ℝ → Triple3) (s t : ℝ) :=
  (Detection.height (diameter (f s)-2*L) + Detection.slope M*(t-s))^2 <
    (diameter (f t)-3*L)^3

lemma Linear.eventual (i : Linear D f) (M : Masses) (L s : ℝ) :
    ∀ᶠ t in atTop, t ∈ D ∧ s < t ∧ Overshoot M L f s t := by
  obtain ⟨T,c,hc,ha,hg⟩ := i
  let K := 2*(Detection.slope M+1)/c
  have hK : 0 < K := by have := Detection.slope_pos M; unfold K; positivity
  have he : Tendsto (fun t : ℝ => c*t) atTop atTop := tendsto_id.const_mul_atTop hc
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop s,
    eventually_gt_atTop (Detection.height (diameter (f s)-2*L)-Detection.slope M*s),
    he.eventually (eventually_ge_atTop (6*L)),he.eventually (eventually_ge_atTop (K^2+3*L)),
    eventually_ge_atTop (0:ℝ)] with t ht hs hx hy hz hq
  refine ⟨ha ht,hs,?_⟩
  have hm := hg t ht
  have hu : c*t/2 ≤ diameter (f t)-3*L := by linarith only [hm,hy]
  have hp : 0 ≤ diameter (f t)-3*L := (by positivity : 0 ≤ c*t/2).trans hu
  have hw : K ≤ √(diameter (f t)-3*L) :=
    Real.le_sqrt_of_sq_le (by linarith only [hm,hz])
  have h₁ := mul_le_mul hu hw hK.le hp
  have h₂ : c*t/2*K = (Detection.slope M+1)*t := by unfold K; field_simp
  rw [h₂] at h₁
  unfold Overshoot
  rw [show (diameter (f t)-3*L)^3 = ((diameter (f t)-3*L)*√(diameter (f t)-3*L))^2 by
    rw [mul_pow,Real.sq_sqrt hp];ring]
  apply (sq_lt_sq₀ (add_nonneg (Detection.height_nonneg _)
    (mul_nonneg (Detection.slope_pos M).le (sub_nonneg.mpr hs.le)))
    (mul_nonneg hp (Real.sqrt_nonneg _))).mpr
  linarith only [h₁,hx]

/-- A strict excess in two diameter readings forces a permanent
linear escape. Neither reading needs a velocity or a pair label. -/
theorem two_readings (H : Journey M e D f) (h : Short M e L) (hs : s ∈ D) :
    AnyExit D f ↔ ∃ t ∈ D, s < t ∧ Overshoot M L f s t := by
  refine ⟨fun i => (i.linear.eventual M L s).exists,?_⟩
  rintro ⟨t,ht,hst,hv⟩
  by_contra hi
  exact hv.not_ge (diameter_bound H h hi hs ht hst.le)

theorem linear_iff (H : Journey M e D f) (h : Short M e L) : AnyExit D f ↔ Linear D f :=
  ⟨AnyExit.linear,fun i => (two_readings H h H.origin).mpr (i.eventual M L 0).exists⟩

lemma Ejected.only (H : Journey M e D f) (h : Short M e L) (i : Ejected D f) :
    ¬ Ejected D (Cycle.next f) ∧ ¬ Ejected D (Cycle.next (Cycle.next f)) := by
  obtain ⟨t,ht,hi⟩ := (observed_iff H h).mp i
  obtain ⟨_,_,hx⟩ := hi.exit H h ht
  exact hx.exclusive

/-- Complete spatial classification of growth faster than the
envelope at negative energy, including all finite binary passages. -/
theorem negative_diameter (A : MaximalFlight M Q V D f) (he : M.energyOf Q V < 0)
    (hs : s ∈ D) :
    let L := scale M (M.energyOf Q V)
    (AnyExit D f ↔ Linear D f) ∧
    (AnyExit D f ↔ ∃ t ∈ D, s < t ∧ Overshoot M L f s t) ∧
    (AnyExit D f ↔ ∀ᶠ t in atTop, t ∈ D ∧ s < t ∧ Overshoot M L f s t) ∧
    (¬ AnyExit D f → ∀ t ∈ D, s ≤ t →
      (diameter (f t)-3*L)^3 ≤
        (Detection.height (diameter (f s)-2*L)+Detection.slope M*(t-s))^2) := by
  have H := journey A
  have h := short_of_negative M he
  exact ⟨linear_iff H h,two_readings H h hs,
    ⟨fun i => i.linear.eventual M _ _,fun i => (two_readings H h hs).mpr i.exists⟩,
    fun i _ ht hst => diameter_bound H h i hs ht hst⟩

end Ejection
end Tidal

end ThreeBody.Space
