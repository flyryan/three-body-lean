module

public import ThreeBody.ObliqueAngles

/-! # Uniform weighted errors at a gap of any size -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Stable
variable (N : Stable P s K Tmax)
include N

lemma weighted_cos_error (ht : t ∈ Ioo 0 P.T) :
    |P.a t * (P.C t - P.C 0)| ≤
      P.ε^3 * ((K*(margin s K Tmax*Tmax) + K^3*Tmax*(K+K))/s) := by
  have hi := Ioo_subset_Ico_self ht
  obtain ⟨hc,hS⟩ := N.on_circle hi
  have hs := N.strength
  have ha := N.gap _ hi
  have he : P.a t * (P.C t - P.C 0) =
      (P.a t * (X P s t - s*P.C 0) +
        P.H t * (P.C t * P.H t + P.S t * (P.a t * P.u t))) / s := by
    unfold X radial tangent
    field_simp
    ring
  have hb := prod_bound (N.H_small hi) ((abs_add_le _ _).trans
    (add_le_add (unit_left hc (N.spin_bound ht)) (unit_left hS (N.au_bound ht))))
  rw [he,abs_div,abs_of_pos hs]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (prod_bound (N.a_bound ht) (N.X_small hi)) hb)) hs.le).trans_eq (by ring)

lemma weighted_sin_error (ht : t ∈ Ioo 0 P.T) :
    |P.a t * (sineRatio P t - 1)| ≤
      P.ε^3 * ((K*sineCap s K Tmax + spinCap K Tmax*(K+K))/s) := by
  have hi := Ioo_subset_Ico_self ht
  obtain ⟨hc,hS⟩ := N.on_circle hi
  have hs := N.strength
  have ha := N.gap _ hi
  have hd := N.sine0
  have he : P.a t * (sineRatio P t - 1) =
      (P.a t * (reducedY P s t - s) +
        reducedH P t * (P.S t * P.H t - P.C t * (P.a t * P.u t))) / s := by
    unfold reducedY Y radial tangent sineRatio reducedH
    field_simp
    ring
  have hb := prod_bound (N.reducedH_small hi) ((abs_sub _ _).trans
    (add_le_add (unit_left hS (N.spin_bound ht)) (unit_left hc (N.au_bound ht))))
  rw [he,abs_div,abs_of_pos hs]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (prod_bound (N.a_bound ht) (N.reducedY_small hi N.short)) hb)) hs.le).trans_eq
      (by ring)

lemma weighted_Q_error (ht : t ∈ Ioo 0 P.T) :
    |P.a t * (Q P s t - 1)| ≤
      P.ε^3 * ((K*K*(4*K^2*Tmax) + K^3*Tmax*K)/(2*s)) := by
  have hi := Ioo_subset_Ico_self ht
  have hs := N.strength
  have ha := N.gap _ hi
  have he : P.a t * (Q P s t - 1) =
      (P.a t * P.a t * drift P s t - P.H t * P.H t) / (2*s) := by
    rw [N.Q_eq ht]
    unfold radial
    field_simp
    ring
  have hb := prod_bound (N.H_small hi) (N.spin_bound ht)
  have hd := prod_bound (prod_bound (N.a_bound ht) (N.a_bound ht)) (N.drift_small hi)
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*s)]
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hd hb))
    (by positivity : 0 ≤ 2*s)).trans_eq (by ring)

lemma weighted_bend_error (ht : t ∈ Ioo 0 P.T) :
    |P.a t * (bending P s t - s)| ≤ P.ε^3 * (K^5 + K^3*Tmax*K) := by
  have hi := Ioo_subset_Ico_self ht
  have ha := N.gap _ hi
  have he : P.a t * (bending P s t - s) =
      P.ε^3 * P.f t * (P.a t * P.a t * (P.a t * P.a t)) - P.H t * P.H t := by
    unfold bending radial
    field_simp
    ring
  have hb := prod_bound (N.H_small hi) (N.spin_bound ht)
  have hh := prod_bound (N.a_bound ht) (N.a_bound ht)
  have hd := prod_bound (prod_bound (abs_of_pos (pow_pos N.small 3)).le (N.force _ ht))
    (prod_bound hh hh)
  rw [he]
  exact ((abs_sub _ _).trans (add_le_add hd hb)).trans_eq (by ring)

end Stable

end ThreeBody.Release.Oblique
