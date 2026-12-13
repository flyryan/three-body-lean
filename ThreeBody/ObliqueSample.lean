module

public import ThreeBody.ObliqueClock

/-! # Limits at moving points, including points tending to the singular scale -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma cluster {ι : Type*} (U : Ultrafilter ι) {x : ι → ℝ} {lo hi : ℝ}
    (hx : ∀ᶠ i in (U : Filter ι), x i ∈ Icc lo hi) :
    ∃ z ∈ Icc lo hi, Tendsto x (U : Filter ι) (𝓝 z) := by
  have hm : Icc lo hi ∈ Ultrafilter.map x U := by
    rw [Ultrafilter.mem_map,← Ultrafilter.mem_coe]
    exact hx
  obtain ⟨z,hz,he⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at he
  exact ⟨z,hz,he⟩

/-- A limiting site along a finer filter of any selection of interior times. -/
structure Site {ι : Type*} (L : Filter ι) (p : ι → Track) (x : ι → ℝ)
    (s lam K Tmax c d z r h : ℝ) : Prop extends Family L p s lam K Tmax c d where
  proper : NeBot L
  interior : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T
  interval : z ∈ Icc 0 K
  cosine : r ∈ Icc (c/2) 1
  positive : h ∈ Icc 0 1
  radius_lim : Tendsto (fun i => (p i).a (x i)) L (𝓝 z)
  cos_lim : Tendsto (fun i => (p i).C (x i)) L (𝓝 r)
  sin_lim : Tendsto (fun i => (p i).S (x i)) L (𝓝 h)

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ}
variable (A : Family L p s lam K Tmax c d)
include A

lemma by_site {y : ι → ℝ} {v : ℝ}
    (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
    (hy : ∀ (l : Filter ι) (z r h : ℝ),
      Site l p x s lam K Tmax c d z r h → Tendsto y l (𝓝 v)) :
    Tendsto y L (𝓝 v) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  have B := A.restrict hu
  have hi := hx.filter_mono hu
  obtain ⟨z,hz,ha⟩ := cluster U (lo := 0) (hi := K) (x := fun i => (p i).a (x i)) (by
    filter_upwards [B.near,hi] with i N ht
    exact ⟨(N.gap _ (Ioo_subset_Ico_self ht)).le,N.radius _ ht⟩)
  obtain ⟨r,hr,hc⟩ := cluster U (lo := c/2) (hi := 1) (x := fun i => (p i).C (x i)) (by
    filter_upwards [B.near,hi] with i N ht
    have ht' := Ioo_subset_Ico_self ht
    exact ⟨(N.cos_floor ht').le,(le_abs_self _).trans (N.on_circle ht').1⟩)
  obtain ⟨h,hh,hs⟩ := cluster U (lo := 0) (hi := 1) (x := fun i => (p i).S (x i)) (by
    filter_upwards [B.near,hi] with i N ht
    have ht' := Ioo_subset_Ico_self ht
    exact ⟨(N.sine _ ht').le,(le_abs_self _).trans (N.on_circle ht').2⟩)
  exact hy _ z r h ⟨B,inferInstance,hi,hz,hr,hh,ha,hc,hs⟩

lemma force_zero (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => (p i).ε^3 * (p i).f (x i)) L (𝓝 0) := by
  apply A.thin_cube.zero_mul_isBoundedUnder_le
  refine ⟨K,?_⟩
  change ∀ᶠ i in L, ‖(p i).f (x i)‖ ≤ K
  filter_upwards [A.near,hx] with i N ht
  exact (Real.norm_eq_abs _).trans_le (N.force _ ht)

lemma close_zero (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => (p i).g (x i) - 3*lam * (p i).C (x i)) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [A.close _ (half_pos hδ),hx] with i N ht
  rw [Real.dist_eq,sub_zero]
  exact (N _ ht).trans_lt (half_lt_self hδ)

end Family

end ThreeBody.Release.Oblique
