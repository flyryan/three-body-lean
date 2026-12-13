module

public import ThreeBody.ObliqueTide

/-! # The regular energy exchange along a collapsing gap -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Site
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {z r h : ℝ}
variable (B : Site L p x s lam K Tmax c d z r h)
include B

lemma f_lim (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => (p i).f (x i)) L (𝓝 (-quad lam r)) := by
  have ht : Tendsto (fun i => (p i).f (x i) - lam * (1 - 3 * (p i).C (x i) ^ 2))
      L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hc _ (half_pos hδ),B.interior] with i N ht
    rw [Real.dist_eq,sub_zero]
    exact (N _ ht).trans_lt (half_lt_self hδ)
  have hh := ht.add ((((B.cos_lim.pow 2).const_mul 3).const_sub 1).const_mul lam)
  simpa only [sub_add_cancel,zero_add,quad,← mul_neg,neg_sub] using hh

lemma au_zero (hz : z = 0) :
    Tendsto (fun i => (p i).a (x i) * (p i).u (x i)) L (𝓝 0) := by
  have ht := (B.radius_lim.mul_const K).sqrt
  rw [hz,zero_mul,Real.sqrt_zero] at ht
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [B.near,B.interior] with i N hx
  have ha := (N.gap _ (Ioo_subset_Ico_self hx)).le
  apply Real.le_sqrt_of_sq_le
  rw [Function.comp_apply,sq_abs,mul_pow,sq ((p i).a (x i)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (N.speed _ hx) ha

lemma exchange_lim (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => exchangeRate (p i) (quad lam c) (x i)) L (𝓝 0) := by
  have ht : Tendsto (fun i => ((p i).f (x i) + quad lam c) *
      ((p i).a (x i) * (p i).u (x i))) L (𝓝 0) := by
    have hv := (B.f_lim hc).add_const (quad lam c)
    by_cases hz : z = 0
    · simpa only [mul_zero] using hv.mul (B.au_zero hz)
    rw [(B.angle_eq hz).1,neg_add_cancel] at hv
    apply hv.zero_mul_isBoundedUnder_le
    refine ⟨K,?_⟩
    change ∀ᶠ i in L, ‖(p i).a (x i) * (p i).u (x i)‖ ≤ K
    filter_upwards [B.near,B.interior] with i N hx
    exact (Real.norm_eq_abs _).trans_le (N.au_bound hx)
  have hh := (ht.add ((B.g_lim.mul B.sin_lim).mul (B.H_zero B.closed))).const_mul 2
  rw [mul_zero,add_zero,mul_zero] at hh
  exact hh

end Site
namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ}
variable (A : Family L p s lam K Tmax c d)
include A

lemma exchange_zero (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ)
    (hx : ∀ᶠ i in L, x i ∈ Icc 0 (p i).T) :
    Tendsto (fun i => exchange (p i) s (quad lam c) (x i)) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, exchange (p i) s (quad lam c) (x i) =
      exchangeRate (p i) (quad lam c) t * x i := by
    filter_upwards [A.near,hx] with i N ht
    exact N.exchange_sample _ ht
  obtain ⟨w,hw,he⟩ := select_points hh
  have hz : Tendsto (fun i => exchangeRate (p i) (quad lam c) (w i)) L (𝓝 0) := by
    apply A.by_refinement hw
    exact fun _ _ _ _ hl B => B.exchange_lim (fun δ hδ => (hc δ hδ).filter_mono hl)
  have hu := hz.zero_mul_isBoundedUnder_le (g := x) (by
    refine ⟨Tmax,?_⟩
    change ∀ᶠ i in L, ‖x i‖ ≤ Tmax
    filter_upwards [A.near,hx] with i N ht
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2.trans N.cap)
  exact hu.congr' (he.mono fun _ h => h.symm)

end Family
namespace Site
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {z r h : ℝ}
variable (B : Site L p x s lam K Tmax c d z r h)
include B

lemma drift_scaled (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => drift (p i) s (x i) / (p i).ε^3) L
      (𝓝 (quad lam c * (z^2-1))) := by
  have hz := (B.exchange_zero hc B.closed).sub
    (((B.radius_lim.pow 2).const_sub 1).const_mul (quad lam c))
  simpa only [exchange, add_sub_cancel_right, zero_sub,← mul_neg,neg_sub] using hz

end Site

end ThreeBody.Release.Oblique
