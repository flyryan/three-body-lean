module

public import ThreeBody.RadialSeriesInverse

/-! # The incoming branch obeys the inverse square law -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

def radiusIn (e k T t : ℝ) := distanceAt e k (T-t)
def speedIn (e k T t : ℝ) := -escapeSpeed e k (radiusIn e k T t)

lemma radiusIn_pos (he : 0 ≤ e) (hk : 0 < k) (ht : t < T) :
    0 < radiusIn e k T t :=
  (distance_spec he hk (sub_pos.mpr ht)).1

theorem radiusIn_deriv (he : 0 ≤ e) (hk : 0 < k) (ht : t < T) :
    HasDerivAt (radiusIn e k T) (speedIn e k T t) t := by
  have h := (distance_rate he hk (sub_pos.mpr ht)).comp t ((hasDerivAt_id' t).const_sub T)
  simp only [mul_neg,mul_one] at h
  exact h

theorem speedIn_deriv (he : 0 ≤ e) (hk : 0 < k) (ht : t < T) :
    HasDerivAt (speedIn e k T) (-(k / radiusIn e k T t ^ 2)) t := by
  have hg := radiusIn_pos he hk ht
  have hr := radiusIn_deriv he hk ht
  have ha := (((hasDerivAt_const t k).div hr hg.ne').const_add e).const_mul 2
  have hd : 0 < 2*(e+k/radiusIn e k T t) := by positivity
  convert! (ha.sqrt hd.ne').neg using 1
  simp only [Pi.div_apply,speedIn,escapeSpeed]
  have hu := sqrt_pos.mpr hd
  field_simp
  ring

lemma speedIn_energy (he : 0 ≤ e) (hk : 0 < k) (ht : t < T) :
    radiusIn e k T t * speedIn e k T t ^ 2 = 2*e*radiusIn e k T t + 2*k := by
  have hg := radiusIn_pos he hk ht
  rw [speedIn,neg_sq,escapeSpeed,sq_sqrt (by positivity)]
  field_simp

lemma radiusIn_end (he : 0 ≤ e) (hk : 0 < k) (T : ℝ) :
    Tendsto (radiusIn e k T) (𝓝[<] T) (𝓝 0) := by
  have hs : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hv : Continuous (fun t : ℝ => T-t) := continuous_const.sub continuous_id
      have hc := (hv.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio T))
      rw [sub_self] at hc
      exact hc
    filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  exact (distance_end he hk).comp hs

end ThreeBody.Sundman.RadialSeries
