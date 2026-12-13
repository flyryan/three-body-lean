module

public import ThreeBody.ObliqueInfall

/-! # Control of the angle through the limiting binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def fallRate (K Tmax : ℝ) := fallCap K Tmax * (1+K)

namespace Stable
variable (N : Stable P s K Tmax)
include N
variable (hb : P.a P.T = 0)
include hb

lemma turn_rate (ht : t ∈ Ioo 0 P.T) :
    |P.H t * P.S t * (1 / P.a t ^ 2 + P.j t)| ≤ P.ε^3 * fallRate K Tmax := by
  have hi := Ioo_subset_Ico_self ht
  have ha := N.gap _ hi
  have hj := N.recoil _ ht
  have hh : |P.H t / P.a t^2| ≤ fallCap K Tmax * P.ε^3 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg (P.a t)),div_le_iff₀ (sq_pos_of_pos ha)]
    exact N.binary_spin hb hi
  have h : |1 + P.a t^2*P.j t| ≤ 1+K := by
    apply (abs_add_le _ _).trans
    rw [abs_one]
    exact add_le_add le_rfl (unit_left (by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ ha.le (N.gap_le_one hi)) ((abs_of_nonneg hj.1).trans_le hj.2))
  rw [show P.H t * P.S t * (1 / P.a t ^ 2 + P.j t) =
      P.H t / P.a t^2 * P.S t * (1 + P.a t^2*P.j t) by field_simp]
  apply (prod_bound (unit_right hh (N.on_circle hi).2) h).trans_eq
  unfold fallRate
  ring

lemma turn_interval {x y : ℝ} (hx : x ∈ Ico 0 P.T) (hy : y ∈ Ico 0 P.T) (hxy : x < y) :
    |P.C y - P.C x| ≤ P.ε^3 * fallRate K Tmax * |y-x| := by
  have hm {z : ℝ} (hz : z ∈ Ioo x y) : z ∈ Ioo 0 P.T :=
    ⟨hx.1.trans_lt hz.1,hz.2.trans hy.2⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope P.C
    (fun z => P.H z * P.S z * (1 / P.a z ^ 2 + P.j z)) hxy
    (N.Cc.mono fun _ h => ⟨hx.1.trans h.1,h.2.trans_lt hy.2⟩)
    (fun _ h => N.dC _ (hm h))
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
  rw [← he]
  exact prod_bound (N.turn_rate hb (hm hz)) le_rfl

lemma turn_dist {x y : ℝ} (hx : x ∈ Ico 0 P.T) (hy : y ∈ Ico 0 P.T) :
    |P.C y - P.C x| ≤ P.ε^3 * fallRate K Tmax * |y-x| := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact N.turn_interval hb hx hy h
  · simp
  · rw [abs_sub_comm,abs_sub_comm y x]
    exact N.turn_interval hb hy hx h

omit hb in
lemma fallRate_pos : 0 < P.ε^3 * fallRate K Tmax := by
  have := N.time.trans_le N.cap
  have := N.bound
  have := N.small
  unfold fallRate fallCap
  positivity

lemma extend_angle : ∃ C' : ℝ → ℝ, ContinuousOn C' (Icc 0 P.T) ∧ EqOn C' P.C (Ico 0 P.T) := by
  have h : LipschitzOnWith (⟨_,N.fallRate_pos.le⟩ : NNReal) P.C (Ico 0 P.T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy x hx
    rw [Real.dist_eq,Real.dist_eq]
    exact N.turn_dist hb hx hy
  obtain ⟨f,hf,he⟩ := h.extend_real
  exact ⟨f,hf.continuous.continuousOn,he.symm⟩

lemma deviation (ht : t ∈ Ico 0 P.T) :
    |P.C t| ≤ P.ε^3 * fallRate K Tmax * Tmax + |P.C 0| := by
  have h := N.turn_dist hb N.start ht
  rw [sub_zero,abs_of_nonneg ht.1] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (ht.2.le.trans N.cap) N.fallRate_pos.le)
  exact calc
    _ = |(P.C t - P.C 0) + P.C 0| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hh le_rfl)

end Stable

end ThreeBody.Release.Oblique
