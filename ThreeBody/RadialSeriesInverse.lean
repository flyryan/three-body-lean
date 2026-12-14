module

public import ThreeBody.RadialSeriesRadius

/-! # Unbounded radial arcs at nonnegative energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

theorem distance_cont (he : 0 ≤ e) (hk : 0 < k) (ht : 0 < t) :
    ContinuousAt (distanceAt e k) t := by
  obtain ⟨hx,hh⟩ := distance_spec he hk ht
  have hm := flight_strict he hk
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    have hb := max_lt ha hx
    have hd := le_max_right a 0
    have h₁ := (hm (mem_Ici.mpr hd) (mem_Ici.mpr hx.le) hb).trans_eq hh
    filter_upwards [Ioi_mem_nhds ht,Ioi_mem_nhds h₁] with u hu hu'
    obtain ⟨hz,hw⟩ := distance_spec he hk hu
    apply (le_max_left a 0).trans_lt
    apply (hm.lt_iff_lt (mem_Ici.mpr hd) (mem_Ici.mpr hz.le)).mp
    rwa [hw]
  intro a ha
  have hd := (hx.trans ha).le
  have h₁ := hh.symm.trans_lt (hm (mem_Ici.mpr hx.le) (mem_Ici.mpr hd) ha)
  filter_upwards [Ioi_mem_nhds ht,Iio_mem_nhds h₁] with u hu hu'
  obtain ⟨hz,hw⟩ := distance_spec he hk hu
  apply (hm.lt_iff_lt (mem_Ici.mpr hz.le) (mem_Ici.mpr hd)).mp
  rwa [hw]

theorem distance_end (he : 0 ≤ e) (hk : 0 < k) :
    Tendsto (distanceAt e k) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with s hs using ha.trans (distance_spec he hk hs).1
  intro a ha
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (flight_pos he hk ha))] with s hs hs'
  obtain ⟨hx,hw⟩ := distance_spec he hk hs
  apply ((flight_strict he hk).lt_iff_lt (mem_Ici.mpr hx.le) (mem_Ici.mpr ha.le)).mp
  rwa [hw]

/-- The positive radial speed at a nonzero radius. -/
def escapeSpeed (e k x : ℝ) := √(2*(e+k/x))

lemma escape_pos (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) :
    0 < escapeSpeed e k x := by unfold escapeSpeed; positivity

lemma element_inv (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) :
    (element e k x)⁻¹ = escapeSpeed e k x := by
  rw [element_at hx.le,inv_div,escapeSpeed,show 2*(e+k/x) = 2*(e*x+k)/x by
    field_simp,sqrt_div (by positivity)]

theorem distance_rate (he : 0 ≤ e) (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (distanceAt e k) (escapeSpeed e k (distanceAt e k t)) t := by
  have hp := (distance_spec he hk ht).1
  rw [← element_inv he hk hp]
  refine HasDerivAt.of_local_left_inverse (distance_cont he hk ht) (flight_rate he hk _)
    (element_pos he hk hp).ne' ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using (distance_spec he hk hs).2

end ThreeBody.Sundman.RadialSeries
