module

public import ThreeBody.ObliqueFall

/-! # Backward spin estimate for an exact binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Stable
variable (N : Stable P s K Tmax)
include N

lemma a_falls : AntitoneOn P.a (Icc 0 P.T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) N.ac
  · intro x hx
    rw [interior_Icc] at hx
    exact (N.da x hx).differentiableAt.differentiableWithinAt
  intro x hx
  rw [interior_Icc] at hx
  rw [(N.da x hx).deriv]
  exact neg_nonpos.mpr (N.approach (Ioo_subset_Ico_self hx))

lemma gap_le_one (ht : t ∈ Ico 0 P.T) : P.a t ≤ 1 := by
  rw [← N.unit]
  exact N.a_falls (left_mem_Icc.mpr N.time.le) (Ico_subset_Icc_self ht) ht.1

lemma spin_later {b : ℝ} (ht : t ∈ Ico 0 P.T) (hb : b ∈ Ioo t P.T) :
    |P.H b - P.H t| ≤ fallCap K Tmax * P.ε^3 * P.a t^2 := by
  have hm {x : ℝ} (hx : x ∈ Ioo t b) : x ∈ Ioo 0 P.T :=
    ⟨ht.1.trans_lt hx.1,hx.2.trans hb.2⟩
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope P.H
    (fun x => P.ε^3 * P.g x * P.a x^2 * P.S x) hb.1
    (N.Hc.mono fun _ h => ⟨ht.1.trans h.1,h.2.trans_lt hb.2⟩)
    (fun _ h => N.dH _ (hm h))
  rw [eq_div_iff (sub_pos.mpr hb.1).ne'] at he
  have hi := hm hx
  have hx' := Ioo_subset_Ico_self hi
  have ha : |P.a x^2| ≤ P.a t^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (N.gap _ hx').le
      (N.a_falls (Ico_subset_Icc_self ht) (Ioo_subset_Icc_self hi) hx.1.le) _
  have htime : |b-t| ≤ Tmax := by
    rw [abs_of_pos (sub_pos.mpr hb.1)]
    exact (sub_le_self _ ht.1).trans (hb.2.le.trans N.cap)
  rw [← he]
  refine (prod_bound (unit_right (prod_bound (prod_bound (abs_of_pos (pow_pos N.small 3)).le
      (N.torque _ hi)) ha) (N.on_circle hx').2) htime).trans_eq ?_
  unfold fallCap
  ring

/-- The rate at the endpoint is uncontrolled. Its spin limit is forced to zero
by the kinetic bound, which suffices for the backward estimate. -/
lemma binary_spin (hb : P.a P.T = 0) (ht : t ∈ Ico 0 P.T) :
    |P.H t| ≤ fallCap K Tmax * P.ε^3 * P.a t^2 := by
  have he := N.spin_end
  simp only [endpointSpin,hb,lt_self_iff_false,ite_false] at he
  have h := le_of_tendsto ((he.sub_const (P.H t)).abs)
    (show ∀ᶠ b in 𝓝[<] P.T, |P.H b - P.H t| ≤ fallCap K Tmax * P.ε^3 * P.a t^2 from by
      filter_upwards [Ioo_mem_nhdsLT ht.2] with b h
      exact N.spin_later ht h)
  rwa [zero_sub,abs_neg] at h

end Stable

end ThreeBody.Release.Oblique
