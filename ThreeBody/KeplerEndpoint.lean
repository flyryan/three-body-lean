module

public import ThreeBody.KeplerCompare

/-! # The end of the comparison at the singularity

The comparison needs no asymptotic shape or limiting velocity at total
collision. A linear upper bound for I and the quadratic approach
inequality are enough to control the singular term r' I.
-/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace ThreeBody.Sundman
variable {C : Arc} {T e a b u t : ℝ} {good : ℝ → Prop} {I W K : ℝ → ℝ}
variable (H : Approach T e good I W K)
include H

lemma Approach.near_end :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ico 0 T, I t ≤ D*(T-t) := by
  have hp := H.time
  refine ⟨|2*W 0| + |e| *(2*T),by positivity,fun t ht => ?_⟩
  have hw := H.increasing (left_mem_Ico.mpr hp) ht ht.1
  have hc : -(2*W t + e*(T+t)) ≤ |2*W 0| + |e| *(2*T) := by
    have hg := mul_le_mul (neg_le_abs e)
      (show T+t ≤ 2*T by linarith only [ht.2]) (add_nonneg hp.le ht.1) (abs_nonneg _)
    linarith only [hw,neg_le_abs (2*W 0),hg]
  linarith only [H.quadratic ht,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ht.2.le)]

lemma Approach.radial_end_bound (ht : t ∈ Ico 0 T) :
    e*(T-t) ≤ -(2*(W t+e*t)) := by
  have h : 2*W t+e*(T+t) ≤ 0 := by
    by_contra! hn
    linarith only [H.positive t ht,H.quadratic ht,mul_pos hn (sub_pos.mpr ht.2)]
  linarith only [h]

namespace Arc

lemma J_lower {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ t ∈ Ico 0 T, I t ≤ D*(T-t)) (h : C.Reach T u) (hu : u < π) :
    e*C.radius u*C.elapsed u -
      (D*(u/C.l)+C.radius u)*(C.a*C.l*sin u) ≤ C.J T e I W u := by
  have hi := hd _ h.physical
  have hw := H.radial_end_bound h.physical
  have he : T-C.time T u = C.elapsed u := by unfold time; ring
  rw [he] at hi hw
  have hr := C.radius_pos h.angle
  have hv : 0 ≤ C.velocity u :=
    (div_pos (mul_pos C.speed (sin_pos_of_pos_of_lt_pi h.angle.1 hu)) (gap_pos h.angle)).le
  have h' := hi.trans (mul_le_mul_of_nonneg_left (C.small_time ⟨h.angle.1,hu.le⟩) hD)
  rw [← C.momentum h.angle,J]
  linarith only [mul_le_mul_of_nonneg_right h' hv,mul_le_mul_of_nonneg_left hw hr.le]

theorem J_nonneg (he : C.e ≤ e)
    (hk : ∀ t ∈ Ioo 0 T, good t → C.k ≤ (K t/2-e)*√(I t))
    (hb : C.Reach T b) : 0 ≤ C.J T e I W b := by
  obtain ⟨D,hD,hd⟩ := H.near_end
  let f (u : ℝ) := e*C.radius u*C.elapsed u -
    (D*(u/C.l)+C.radius u)*(C.a*C.l*sin u)
  have hc : Continuous f := by
    unfold f radius elapsed
    fun_prop
  have hl : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hf : f 0 = 0 := by simp [f]
    simpa only [hf] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT (lt_min hb.angle.1 pi_pos)] with u hu
  obtain ⟨hub,hp⟩ := lt_min_iff.mp hu.2
  exact (J_lower H hD hd (hb.earlier hu.1 hub.le) hp).trans (J_mono H he hk hu.1 hb hub.le)

lemma excess_deriv (hu : u ∈ Ioo 0 (2*π)) (ht : C.time T u ∈ Ioo 0 T)
    (hg : good (C.time T u)) :
    HasDerivAt (C.excess T I) (C.radius u/C.l * C.J T e I W u/C.radius u^2) u := by
  have hr := C.radius_pos hu
  have dr := C.radius_deriv hu
  have di := (H.size_deriv _ ht hg).comp u (C.time_deriv T u)
  convert! ((di.div dr hr.ne').sub dr) using 1
  unfold J
  simp only [Function.comp_apply]
  have := C.speed
  field_simp
  ring

theorem excess_mono (he : C.e ≤ e)
    (hk : ∀ t ∈ Ioo 0 T, good t → C.k ≤ (K t/2-e)*√(I t))
    (ha : 0 < a) (hb : C.Reach T b) (hab : a ≤ b) :
    C.excess T I a ≤ C.excess T I b := by
  have ht : MapsTo (C.time T) (Icc a b) (Icc 0 T) :=
    fun _ h => Ico_subset_Icc_self (hb.earlier (ha.trans_le h.1) h.2).physical
  have hr := C.radius_cont.continuousOn (s := Icc a b)
  apply H.pieces.reverse_compare hab (C.time_cont T).continuousOn (hb.anti ha.le)
    (fun _ h => (hb.earlier (ha.trans h.1) h.2).physical)
    (((H.size.comp (C.time_cont T).continuousOn ht).div hr
      (fun _ h => (C.radius_pos (hb.earlier (ha.trans_le h.1) h.2).angle).ne')).sub hr)
  intro u hu hg
  have h := hb.earlier (ha.trans hu.1) hu.2.le
  exact ⟨_,div_nonneg (mul_nonneg (div_pos (C.radius_pos h.angle) C.speed).le
    (J_nonneg H he hk h)) (sq_nonneg _),
    excess_deriv H h.angle (hb.interior (ha.trans hu.1) hu.2) hg⟩

theorem compare (he : C.e ≤ e)
    (hk : ∀ t ∈ Ioo 0 T, good t → C.k ≤ (K t/2-e)*√(I t))
    (hb : C.Reach T b) :
    C.radius b ^ 2 ≤ I (C.time T b) := by
  have hm : 0 ≤ C.excess T I b := by
    have hl : Tendsto (fun u => -C.radius u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (C.radius_cont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.neg
    apply le_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsGT hb.angle.1] with u hu
    have h := hb.earlier hu.1 hu.2.le
    refine le_trans ?_ (excess_mono H he hk hu.1 hb hu.2.le)
    unfold excess
    linarith only [div_pos (H.positive _ h.physical) (C.radius_pos h.angle)]
  unfold excess at hm
  rw [sq]
  exact (le_div_iff₀ (C.radius_pos hb.angle)).mp (sub_nonneg.mp hm)

end Arc
end ThreeBody.Sundman
