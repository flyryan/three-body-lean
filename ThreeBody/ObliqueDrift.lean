module

public import ThreeBody.ObliqueBounds

/-! # Uniform control of energy, spin and eccentricity all the way to alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def margin (s K Tmax : ℝ) := K^3 * Tmax * K * (s+K+K) + (2*K^3 + 2*K^3)

namespace Near
variable (N : Near P s lam K Tmax c)
include N

lemma change {y : ℝ → ℝ} {B : ℝ} (ht : t ∈ Icc 0 P.T)
    (hc : ContinuousOn y (Icc 0 P.T))
    (hd : ∀ x ∈ Ioo 0 P.T, ∃ r, HasDerivAt y r x ∧ |r| ≤ B) :
    |y t - y 0| ≤ B * Tmax := by
  rcases ht.1.eq_or_lt with he | hp
  · obtain ⟨x,hx,hx'⟩ := exists_between N.time
    obtain ⟨r,_,hr⟩ := hd _ ⟨hx,hx'⟩
    rw [← he, sub_self, abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans hr) (N.time.trans_le N.cap).le
  have sub : Ioo 0 t ⊆ Ioo 0 P.T := Ioo_subset_Ioo_right ht.2
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope y (deriv y) hp
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun z hz => (hd z (sub hz)).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨r,hdr,hr⟩ := hd _ (sub hx)
  rw [hdr.deriv, sub_zero, eq_div_iff hp.ne'] at he
  rw [← he, abs_mul, abs_of_pos hp]
  exact mul_le_mul hr (ht.2.trans N.cap) hp.le ((abs_nonneg _).trans hr)

lemma H_small (ht : t ∈ Icc 0 P.T) : |P.H t| ≤ P.ε^3 * K^3 * Tmax := by
  have hh := N.change (B := P.ε^3 * K^3) ht N.ordinary.2.1 (by
    intro x hx
    refine ⟨_,N.dH x hx,?_⟩
    have ha := N.a_bound hx
    have hg := N.torque x hx
    have hs := (N.on_circle (Ioo_subset_Ico_self hx)).2
    rw [sq (P.a x)]
    exact (unit_right (prod_bound (prod_bound
      (abs_of_pos (pow_pos N.small 3)).le hg) (prod_bound ha ha)) hs).trans_eq (by ring))
  rwa [N.zero,sub_zero] at hh

lemma H_nonneg : 0 ≤ P.H P.T := by
  apply ge_of_tendsto (end_tendsto N.time N.ordinary.2.1)
  filter_upwards [Ioo_mem_nhdsLT N.time] with x hx
  exact N.zero.symm.le.trans (N.H_inc N.start (Ioo_subset_Ico_self hx) hx.1).le

lemma drift_small (ht : t ∈ Icc 0 P.T) :
    |drift P s t| ≤ P.ε^3 * (4*K^2) * Tmax := by
  have hh := N.change (B := P.ε^3 * (4*K^2)) ht N.drift_cont (by
    intro x hx
    exact ⟨_,N.drift_deriv hx,
      prod_bound (abs_of_pos (pow_pos N.small 3)).le (N.drift_force hx)⟩)
  rw [show drift P s 0 = 0 by simp [drift,N.rest,N.zero,N.unit],sub_zero] at hh
  exact hh

lemma turn {v : ℝ} (ht : t ∈ Ioo 0 P.T) (hv : |v| ≤ s+K+K) :
    |P.H t * P.j t * v| ≤ P.ε^3 * K^3 * Tmax * K * (s+K+K) := by
  have hj : |P.j t| ≤ K := (abs_of_nonneg (N.recoil _ ht).1).trans_le (N.recoil _ ht).2
  exact prod_bound (prod_bound (N.H_small (Ioo_subset_Icc_self ht)) hj) hv

lemma X_small (ht : t ∈ Icc 0 P.T) :
    |X P s t - s * P.C 0| ≤ P.ε^3 * margin s K Tmax * Tmax := by
  rw [show s * P.C 0 = X P s 0 by simp [X,radial,tangent,N.zero,mul_comm]]
  apply N.change ht N.XY_cont.1
  intro x hx
  refine ⟨_,N.X_deriv hx,?_⟩
  obtain ⟨hc,hs⟩ := N.on_circle (Ioo_subset_Ico_self hx)
  obtain ⟨ha,hb⟩ := N.forcing hx
  apply ((abs_add_le _ _).trans (add_le_add (N.turn hx (N.XY_bound hx).2)
    (prod_bound (abs_of_pos (pow_pos N.small 3)).le
      ((abs_sub _ _).trans (add_le_add (unit_left hc ha) (unit_left hs hb)))))).trans_eq
  unfold margin
  ring

lemma Y_small (ht : t ∈ Icc 0 P.T) :
    |Y P s t - s * P.S 0| ≤ P.ε^3 * margin s K Tmax * Tmax := by
  rw [show s * P.S 0 = Y P s 0 by simp [Y,radial,tangent,N.zero,mul_comm]]
  apply N.change ht N.XY_cont.2
  intro x hx
  refine ⟨_,N.Y_deriv hx,?_⟩
  obtain ⟨hc,hs⟩ := N.on_circle (Ioo_subset_Ico_self hx)
  obtain ⟨ha,hb⟩ := N.forcing hx
  apply ((abs_add_le _ _).trans (add_le_add
    ((abs_neg _).trans_le (N.turn hx (N.XY_bound hx).1))
    (prod_bound (abs_of_pos (pow_pos N.small 3)).le
      ((abs_add_le _ _).trans (add_le_add (unit_left hs ha) (unit_left hc hb)))))).trans_eq
  unfold margin
  ring

end Near

end ThreeBody.Release.Oblique
