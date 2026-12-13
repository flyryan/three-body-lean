module

public import ThreeBody.ObliqueSteady

/-! # Interior sampling including the angular boundary layer -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

structure Locus {ι : Type*} (L : Filter ι) (p : ι → Track) (x : ι → ℝ)
    (s lam K Tmax M v z r h : ℝ) : Prop extends Layer L p s lam K Tmax M v where
  proper : NeBot L
  interior : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T
  interval : z ∈ Icc 0 K
  cosine : r ∈ Icc (-1) 1
  positive : h ∈ Icc 0 1
  radius_lim : Tendsto (fun i => (p i).a (x i)) L (𝓝 z)
  cos_lim : Tendsto (fun i => (p i).C (x i)) L (𝓝 r)
  sin_lim : Tendsto (fun i => (p i).S (x i)) L (𝓝 h)


namespace Layer
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v : ℝ}
variable (A : Layer L p s lam K Tmax M v)
include A

lemma by_locus {y : ι → ℝ} {val : ℝ}
    (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
    (hy : ∀ (l : Filter ι) (z r h : ℝ),
      Locus l p x s lam K Tmax M v z r h → Tendsto y l (𝓝 val)) :
    Tendsto y L (𝓝 val) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  have B := A.restrict hu
  have hi := hx.filter_mono hu
  obtain ⟨z,hz,ha⟩ := cluster U (lo := 0) (hi := K) (x := fun i => (p i).a (x i)) (by
    filter_upwards [B.band,hi] with i N ht
    exact ⟨(N.gap _ (Ioo_subset_Ico_self ht)).le,N.radius _ ht⟩)
  obtain ⟨r,hr,hc⟩ := cluster U (lo := -1) (hi := 1) (x := fun i => (p i).C (x i)) (by
    filter_upwards [B.band,hi] with i N ht
    have ht' := Ioo_subset_Ico_self ht
    exact abs_le.mp (N.on_circle ht').1)
  obtain ⟨h,hh,hs⟩ := cluster U (lo := 0) (hi := 1) (x := fun i => (p i).S (x i)) (by
    filter_upwards [B.band,hi] with i N ht
    have ht' := Ioo_subset_Ico_self ht
    exact ⟨(N.sine _ ht').le,(le_abs_self _).trans (N.on_circle ht').2⟩)
  exact hy _ z r h ⟨B,inferInstance,hi,hz,hr,hh,ha,hc,hs⟩


lemma force_zero (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => (p i).ε^3 * (p i).f (x i)) L (𝓝 0) := by
  apply A.thin_cube.zero_mul_isBoundedUnder_le
  refine ⟨K,?_⟩
  change ∀ᶠ i in L, ‖(p i).f (x i)‖ ≤ K
  filter_upwards [A.band,hx] with i N ht
  exact (Real.norm_eq_abs _).trans_le (N.force _ ht)

end Layer

namespace Locus
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v z r h : ℝ}
variable (B : Locus L p x s lam K Tmax M v z r h)
include B

lemma inside : ∀ᶠ i in L, x i ∈ Ico 0 (p i).T :=
  B.interior.mono fun _ ht => Ioo_subset_Ico_self ht

lemma radial_lim : Tendsto (fun i => radial (p i) s (x i)) L (𝓝 (h*s)) := by
  have hr := (B.cos_lim.mul (B.X_zero B.inside)).add (B.sin_lim.mul (B.Y_limit B.inside))
  rw [mul_zero,zero_add] at hr
  refine hr.congr' ?_
  filter_upwards [B.band,B.interior] with i N ht
  exact (N.inverse_radial (Ioo_subset_Ico_self ht)).symm

lemma Q_lim : Tendsto (fun i => Q (p i) s (x i)) L (𝓝 ((s+h*s)/(2*s))) := by
  have hh := (((B.radial_lim.const_add s).add
    (B.radius_lim.mul (B.drift_zero B.inside))).div_const (2*s))
  rw [mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [B.band,B.interior] with i N ht
  exact (N.Q_eq ht).symm

lemma H_zero : Tendsto (fun i => (p i).H (x i)) L (𝓝 0) := by
  have hh := (B.H_scaled B.inside).mul B.thin
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [B.band] with i N
  exact div_mul_cancel₀ _ N.small.ne'

lemma angle_eq (hz : z ≠ 0) : r = 0 ∧ h = 1 := by
  have := B.proper
  have hv := ((B.H_zero.pow 2).div B.radius_lim hz).const_sub s
  norm_num at hv
  have hs : h*s = s := tendsto_nhds_unique B.radial_lim hv
  have hh : h = 1 := mul_right_cancel₀ B.strength.ne' (hs.trans (one_mul s).symm)
  have hy : r^2+h^2=1 := by
    apply tendsto_nhds_unique_of_eventuallyEq ((B.cos_lim.pow 2).add (B.sin_lim.pow 2))
      tendsto_const_nhds
    filter_upwards [B.band,B.interior] with i N ht
    exact N.circle _ (Ioo_subset_Ico_self ht)
  rw [hh] at hy
  exact ⟨by nlinarith only [hy],hh⟩

lemma moment_lim {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun i => rate (p i) s n (x i)) L (𝓝 (z^n)) := by
  have hs := B.strength
  have := B.positive.1
  have hq : 0 < (s+h*s)/(2*s) := by positivity
  have hb := B.radial_lim.add ((B.force_zero B.interior).mul (B.radius_lim.pow 3))
  rw [zero_mul,add_zero] at hb
  have hh := (hb.mul (B.radius_lim.pow n)).div ((B.Q_lim.pow (n+2)).const_mul s)
    (mul_ne_zero hs.ne' (pow_ne_zero _ hq.ne'))
  by_cases hz : z = 0
  · rw [hz,zero_pow hn,mul_zero,zero_div] at hh
    rw [hz,zero_pow hn]
    exact hh
  have hu : (s+h*s)/(2*s) = 1 := by
    rw [(B.angle_eq hz).2]
    field_simp
    ring
  rw [hu,(B.angle_eq hz).2,one_mul,one_pow,mul_one,mul_div_cancel_left₀ _ hs.ne'] at hh
  exact hh

end Locus

end ThreeBody.Release.Oblique
