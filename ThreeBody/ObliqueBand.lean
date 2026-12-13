module

public import ThreeBody.ObliqueLayer

/-! # Bounds valid before either type of endpoint -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- Keep only hypotheses available without a choice of final side or any
assumption on the terminal velocity. -/
structure Band (P : Track) (s K Tmax : ℝ) : Prop extends Law P s, Control P K where
  strength : 0 < s
  bound : 0 < K
  cap : P.T ≤ Tmax

namespace Band
variable (N : Band P s K Tmax)
include N

lemma a_bound (ht : t ∈ Ioo 0 P.T) : |P.a t| ≤ K :=
  (abs_of_pos (N.gap _ (Ioo_subset_Ico_self ht))).trans_le (N.radius t ht)

lemma au_bound (ht : t ∈ Ioo 0 P.T) : |P.a t * P.u t| ≤ K := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  apply abs_le_of_sq_le_sq _ N.bound.le
  rw [mul_pow,sq (P.a t),mul_assoc,sq K]
  exact mul_le_mul (N.radius t ht) (N.speed t ht)
    (mul_nonneg ha.le (sq_nonneg _)) N.bound.le

lemma spin_bound (ht : t ∈ Ioo 0 P.T) : |P.H t| ≤ K := by
  apply abs_le_of_sq_le_sq _ N.bound.le
  rw [sq K]
  exact (N.spin _ ht).trans (mul_le_mul_of_nonneg_left (N.radius _ ht) N.bound.le)

lemma tangent_bound (ht : t ∈ Ioo 0 P.T) : |tangent P t| ≤ K := by
  apply abs_le_of_sq_le_sq _ N.bound.le
  unfold tangent
  rw [mul_pow,sq K]
  exact (mul_le_mul_of_nonneg_right (N.spin _ ht) (sq_nonneg (P.u t))).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (N.speed t ht) N.bound.le))

lemma radial_bound (ht : t ∈ Ioo 0 P.T) : |radial P s t| ≤ s+K := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  apply (abs_sub _ _).trans
  rw [abs_of_pos N.strength, abs_of_nonneg (div_nonneg (sq_nonneg _) ha.le)]
  exact add_le_add le_rfl ((div_le_iff₀ ha).mpr (N.spin _ ht))

lemma XY_bound (ht : t ∈ Ioo 0 P.T) :
    |X P s t| ≤ s+K+K ∧ |Y P s t| ≤ s+K+K := by
  obtain ⟨hc,hs⟩ := N.on_circle (Ioo_subset_Ico_self ht)
  have ha := N.radial_bound ht
  have hb := N.tangent_bound ht
  exact ⟨(abs_sub _ _).trans (add_le_add (unit_left hc ha) (unit_left hs hb)),
    (abs_add_le _ _).trans (add_le_add (unit_left hs ha) (unit_left hc hb))⟩

lemma forcing (ht : t ∈ Ioo 0 P.T) : |α P t| ≤ 2*K^3 ∧ |β P t| ≤ 2*K^3 := by
  have hs := (N.on_circle (Ioo_subset_Ico_self ht)).2
  have hh := N.spin_bound ht
  have hg := N.torque t ht
  have ha := N.a_bound ht
  constructor
  · exact (unit_right (prod_bound (prod_bound (prod_bound
      (by norm_num : |(-2:ℝ)| ≤ 2) hh) hg) ha) hs).trans_eq (by ring)
  exact ((abs_add_le _ _).trans (add_le_add
    (prod_bound (unit_right (prod_bound hg ha) hs) (N.au_bound ht))
    (prod_bound (prod_bound hh (N.force _ ht)) ha))).trans_eq (by ring)

lemma drift_force (ht : t ∈ Ioo 0 P.T) :
    |2 * (P.f t * (P.a t * P.u t) + P.g t * P.S t * P.H t)| ≤ 4*K^2 := by
  have hs := (N.on_circle (Ioo_subset_Ico_self ht)).2
  exact (prod_bound (by norm_num : |(2:ℝ)| ≤ 2) ((abs_add_le _ _).trans (add_le_add
    (prod_bound (N.force _ ht) (N.au_bound ht))
    (prod_bound (unit_right (N.torque _ ht) hs) (N.spin_bound ht))))).trans_eq (by ring)

lemma XY_cont : ContinuousOn (X P s) (Ico 0 P.T) ∧ ContinuousOn (Y P s) (Ico 0 P.T) := by
  have hu := N.uc
  have hh := N.Hc
  have hc := N.Cc
  have hs := N.Sc
  have hr : ContinuousOn (radial P s) (Ico 0 P.T) :=
    continuousOn_const.sub ((hh.pow 2).div (N.ac.mono Ico_subset_Icc_self) (fun _ h => (N.gap _ h).ne'))
  have hb : ContinuousOn (tangent P) (Ico 0 P.T) := hh.mul hu
  exact ⟨(hc.mul hr).sub (hs.mul hb),(hs.mul hr).add (hc.mul hb)⟩

lemma drift_cont : ContinuousOn (drift P s) (Ico 0 P.T) := by
  have hu := N.uc
  have hh := N.Hc
  exact ((hu.pow 2).add ((hh.pow 2).div ((N.ac.mono Ico_subset_Icc_self).pow 2)
    (fun _ h => pow_ne_zero 2 (N.gap _ h).ne'))).sub
      (continuousOn_const.mul ((continuousOn_const.div (N.ac.mono Ico_subset_Icc_self)
        (fun _ h => (N.gap _ h).ne')).sub continuousOn_const))

lemma change {y : ℝ → ℝ} {B : ℝ} (ht : t ∈ Ico 0 P.T)
    (hc : ContinuousOn y (Ico 0 P.T))
    (hd : ∀ x ∈ Ioo 0 P.T, ∃ r, HasDerivAt y r x ∧ |r| ≤ B) :
    |y t - y 0| ≤ B * Tmax := by
  rcases ht.1.eq_or_lt with he | hp
  · obtain ⟨x,hx,hx'⟩ := exists_between N.time
    obtain ⟨r,_,hr⟩ := hd _ ⟨hx,hx'⟩
    rw [← he, sub_self, abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans hr) (N.time.trans_le N.cap).le
  have sub : Ioo 0 t ⊆ Ioo 0 P.T := Ioo_subset_Ioo_right ht.2.le
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope y (deriv y) hp
    (hc.mono (fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩))
    (fun z hz => (hd z (sub hz)).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨r,hdr,hr⟩ := hd _ (sub hx)
  rw [hdr.deriv, sub_zero, eq_div_iff hp.ne'] at he
  rw [← he, abs_mul, abs_of_pos hp]
  exact mul_le_mul hr (ht.2.le.trans N.cap) hp.le ((abs_nonneg _).trans hr)

lemma H_small (ht : t ∈ Ico 0 P.T) : |P.H t| ≤ P.ε^3 * K^3 * Tmax := by
  have hh := N.change (B := P.ε^3 * K^3) ht N.Hc (by
    intro x hx
    refine ⟨_,N.dH x hx,?_⟩
    have ha := N.a_bound hx
    have hg := N.torque x hx
    have hs := (N.on_circle (Ioo_subset_Ico_self hx)).2
    rw [sq (P.a x)]
    exact (unit_right (prod_bound (prod_bound
      (abs_of_pos (pow_pos N.small 3)).le hg) (prod_bound ha ha)) hs).trans_eq (by ring))
  rwa [N.zero,sub_zero] at hh

lemma drift_small (ht : t ∈ Ico 0 P.T) :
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
  exact prod_bound (prod_bound (N.H_small (Ioo_subset_Ico_self ht)) hj) hv

lemma X_small (ht : t ∈ Ico 0 P.T) :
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

lemma Y_small (ht : t ∈ Ico 0 P.T) :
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

end Band

end ThreeBody.Release.Oblique
