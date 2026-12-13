module

public import ThreeBody.ObliqueLayerBounds

/-! # Approach speed without assuming a side of alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

structure Steady (P : Track) (s K Tmax : ℝ) : Prop extends Band P s K Tmax where
  largeY : ∀ t ∈ Ico 0 P.T, s/2 ≤ Y P s t
  smallX : ∀ t ∈ Ico 0 P.T, |X P s t| ≤ s/4
  slow : ∀ t ∈ Ico 0 P.T, |P.H t| ≤ s/4
  smallForce : P.ε^3 * K^4 < s/4
  smallDrift : ∀ t ∈ Ioo 0 P.T, |P.a t * drift P s t| ≤ s/4

namespace Layer
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v : ℝ}
variable (A : Layer L p s lam K Tmax M v)
include A

lemma steady : ∀ᶠ i in L, Steady (p i) s K Tmax := by
  have hp : 0 < s/4 := by have := A.strength; positivity
  have h₁ := (A.sin_one.const_mul s).sub A.lenz_err
  rw [mul_one,sub_zero] at h₁
  have h₂ := A.lenz_err.add (A.cos_zero.const_mul s).abs
  rw [mul_zero,abs_zero,add_zero] at h₂
  have h₃ := (A.thin_cube.mul_const (K^3)).mul_const Tmax
  rw [zero_mul,zero_mul] at h₃
  have h₄ := A.thin_cube.mul_const (K^4)
  rw [zero_mul] at h₄
  have h₅ := ((A.thin_cube.mul_const (4*K^2)).mul_const Tmax).const_mul K
  rw [zero_mul,zero_mul,mul_zero] at h₅
  filter_upwards [A.band,h₁.eventually (lt_mem_nhds (half_lt_self A.strength)),
    h₂.eventually (gt_mem_nhds hp),h₃.eventually (gt_mem_nhds hp),
    h₄.eventually (gt_mem_nhds hp),h₅.eventually (gt_mem_nhds hp)]
    with i N hY hX hH hF hD
  refine ⟨N,?_,?_,fun _ ht => (N.H_small ht).trans (le_of_lt hH), hF,?_⟩
  · intro t ht
    exact (le_of_lt hY).trans (by linarith only [(abs_le.mp (N.Y_small ht)).1])
  · intro t ht
    apply le_trans _ (le_of_lt hX)
    have hh := (abs_add_le _ _).trans (add_le_add (N.X_small ht) (le_refl |s * (p i).C 0|))
    rwa [sub_add_cancel] at hh
  intro t ht
  exact (prod_bound (N.a_bound ht) (N.drift_small (Ioo_subset_Ico_self ht))).trans
    (le_of_lt hD)

end Layer

namespace Steady
variable (N : Steady P s K Tmax)
include N

lemma Q_floor (ht : t ∈ Ioo 0 P.T) : 1/4 ≤ Q P s t := by
  have hi := Ioo_subset_Ico_self ht
  have hs := N.strength
  have h₁ := (abs_le.mp (unit_left (N.on_circle hi).1 (N.smallX _ hi))).1
  have h₂ := mul_nonneg (N.sine _ hi).le ((half_pos hs).le.trans (N.largeY _ hi))
  have h₃ := (abs_le.mp (N.smallDrift _ ht)).1
  rw [N.Q_eq ht,N.inverse_radial hi,le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂,h₃]

lemma moving (ht : t ∈ Ioo 0 P.T) (hu : |P.u t| ≤ 1) :
    0 < s / P.a t ^ 2 - P.H t ^ 2 / P.a t ^ 3 + P.ε ^ 3 * P.f t * P.a t := by
  have hi := Ioo_subset_Ico_self ht
  have ha := N.gap _ hi
  have hs := N.strength
  have hY := N.largeY _ hi
  unfold Y at hY
  have hb : |P.C t * tangent P t| ≤ s/4 :=
    unit_left (N.on_circle hi).1 (unit_right (N.slow _ hi) hu)
  have hr : s/4 ≤ radial P s t := by
    have hh : s/4 ≤ P.S t * radial P s t := by linarith only [hY,(abs_le.mp hb).2]
    have hp := pos_of_mul_pos_right ((by positivity : 0 < s/4).trans_le hh)
      (N.sine _ hi).le
    exact hh.trans (mul_le_of_le_one_left hp.le ((le_abs_self _).trans (N.on_circle hi).2))
  have hF : |P.ε ^ 3 * P.f t * P.a t ^ 3| < s/4 := by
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

end Steady

end ThreeBody.Release.Oblique
