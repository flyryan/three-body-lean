module

public import ThreeBody.ObliqueSine

/-! # A nondegenerate comparison clock for every release angle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

structure Stable (P : Track) (s K Tmax : ℝ) : Prop extends Sector P s K Tmax where
  short : P.ε ≤ 1
  largeY : ∀ t ∈ Ico 0 P.T, s/2 ≤ reducedY P s t
  xErr : ∀ t ∈ Ico 0 P.T, |X P s t - s*P.C 0| ≤ s/8
  slow : ∀ t ∈ Ico 0 P.T, |reducedH P t| ≤ s/4
  smallForce : P.ε^3 * K^4 < s/8
  smallDrift : ∀ t ∈ Ioo 0 P.T, |P.a t * drift P s t| ≤ s/8

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

lemma thin_cube : Tendsto (fun i => (p i).ε^3) L (𝓝 0) := by
  simpa using A.thin.pow 3

lemma stable : ∀ᶠ i in L, Stable (p i) s K Tmax := by
  have hs := A.strength
  have hp : 0 < s/8 := by positivity
  have h₁ := A.thin_cube.mul_const (sineCap s K Tmax)
  rw [zero_mul] at h₁
  have h₂ := (A.thin_cube.mul_const (margin s K Tmax)).mul_const Tmax
  rw [zero_mul,zero_mul] at h₂
  have h₃ := A.thin_cube.mul_const (spinCap K Tmax)
  rw [zero_mul] at h₃
  have h₄ := A.thin_cube.mul_const (K^4)
  rw [zero_mul] at h₄
  have h₅ := ((A.thin_cube.mul_const (4*K^2)).mul_const Tmax).const_mul K
  rw [zero_mul,zero_mul,mul_zero] at h₅
  filter_upwards [A.sector,A.thin.eventually (gt_mem_nhds zero_lt_one),
    h₁.eventually (gt_mem_nhds (half_pos hs)),h₂.eventually (gt_mem_nhds hp),
    h₃.eventually (gt_mem_nhds (by positivity : 0 < s/4)),
    h₄.eventually (gt_mem_nhds hp),h₅.eventually (gt_mem_nhds hp)]
    with i N he hY hX hH hF hD
  refine ⟨N,le_of_lt he,?_,fun _ ht => (N.X_small ht).trans (le_of_lt hX),
    fun _ ht => (N.reducedH_small ht).trans (le_of_lt hH),hF,?_⟩
  · intro t ht
    linarith only [(abs_le.mp (N.reducedY_small ht (le_of_lt he))).1,hY]
  intro t ht
  exact (prod_bound (N.a_bound ht) (N.drift_small (Ioo_subset_Ico_self ht))).trans
    (le_of_lt hD)

end Window

lemma normal_Y (P : Track) (s t : ℝ) :
    reducedY P s t = sineRatio P t * radial P s t + P.C t * (reducedH P t * P.u t) := by
  unfold reducedY sineRatio Y tangent reducedH
  ring

namespace Stable
variable (N : Stable P s K Tmax)
include N

lemma Q_floor (ht : t ∈ Ioo 0 P.T) : 1/4 ≤ Q P s t := by
  have hi := Ioo_subset_Ico_self ht
  have hs := N.strength
  have hc := mul_le_mul_of_nonneg_left (N.cos_product hi) hs.le
  have h₁ := (abs_le.mp (unit_left (N.on_circle hi).1 (N.xErr _ hi))).1
  have hy : 0 ≤ Y P s t := by
    have hh : 0 < Y P s t / P.S 0 := (half_pos hs).trans_le (N.largeY t hi)
    exact ((div_pos_iff_of_pos_right N.sine0).mp hh).le
  have h₂ := mul_nonneg (N.sine _ hi).le hy
  have h₃ := (abs_le.mp (N.smallDrift _ ht)).1
  rw [N.Q_eq ht,N.inverse_radial hi,le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂,h₃,hc]

lemma moving (ht : t ∈ Ioo 0 P.T) (hu : |P.u t| ≤ 1) :
    0 < s / P.a t ^ 2 - P.H t ^ 2 / P.a t ^ 3 + P.ε ^ 3 * P.f t * P.a t := by
  have hi := Ioo_subset_Ico_self ht
  have ha := N.gap _ hi
  have hs := N.strength
  have hY := N.largeY _ hi
  rw [normal_Y] at hY
  have hb := unit_left (N.on_circle hi).1 (unit_right (N.slow _ hi) hu)
  have hr : s/8 ≤ radial P s t := by
    have hh : s/4 ≤ sineRatio P t * radial P s t :=
      by linarith only [hY,(abs_le.mp hb).2]
    have hp := pos_of_mul_pos_right ((by positivity : 0 < s/4).trans_le hh) (N.ratio hi).1.le
    linarith only [hh,mul_le_mul_of_nonneg_right (N.ratio hi).2 hp.le]
  have hF : |P.ε ^ 3 * P.f t * P.a t ^ 3| < s/8 := by
    have hz := (N.a_bound ht)
    have hv := prod_bound (prod_bound (abs_of_pos (pow_pos N.small 3)).le
      (N.force _ ht)) (prod_bound (prod_bound hz hz) hz)
    rw [show P.a t * P.a t * P.a t = P.a t ^ 3 by ring,
      show P.ε^3*K*(K*K*K) = P.ε^3*K^4 by ring] at hv
    exact hv.trans_lt N.smallForce
  have hg : 0 < radial P s t + P.ε^3 * P.f t * P.a t ^ 3 :=
    by linarith only [hr,(abs_lt.mp hF).1]
  convert! div_pos hg (sq_pos_of_pos ha) using 1
  unfold radial
  field_simp

lemma approach (ht : t ∈ Ico 0 P.T) : 0 ≤ P.u t := by
  by_contra! hu
  have ht0 : 0 < t := ht.1.lt_of_ne (by
    intro h
    rw [← h,N.rest] at hu
    exact lt_irrefl _ hu)
  let w := max (-1) (P.u t)
  have h₁ : w < 0 := max_lt (by norm_num) hu
  have h₂ : P.u t ≤ w := le_max_right _ _
  obtain ⟨z,hz,he,_,hd⟩ := first_upcrossing (f := fun z => w - P.u z) ht0
    (by rw [N.rest,sub_zero]; exact h₁) (sub_nonneg.mpr h₂)
    (continuousOn_const.sub (N.uc.mono (fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩)))
  have hi : z ∈ Ioo 0 P.T := ⟨hz.1,hz.2.trans_lt ht.2⟩
  have hb : |P.u z| ≤ 1 := by
    rw [← sub_eq_zero.mp he]
    exact abs_le.mpr ⟨le_max_left _ _,h₁.le.trans zero_le_one⟩
  exact (N.moving hi hb).not_ge (neg_nonneg.mp (hd _ ((N.du z hi).const_sub w)))

end Stable

end ThreeBody.Release.Oblique
