module

public import ThreeBody.SpaceSearchCasts

/-! # Finite oracle accuracy and its effect on the clock and midpoint -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

/-- Only the inputs at the current precision and orders below N matter. -/
structure AccurateAt (o : Oracle) (a : ℕ → Sphere) (T : ℝ) (b : Box) : Prop where
  time : |T - (o.time b.k:ℝ)| ≤ (noise b.k:ℝ)
  coeff : ∀ m < b.N, ∀ i,
    |sample (a m) i - (o.coeff b.k m i:ℝ)| ≤ (noise b.k:ℝ)

lemma Accurate.onBox (H : Accurate o a T) (b : Box) : AccurateAt o a T b :=
  ⟨H.time _, fun m _ i => H.coeff _ m i⟩

lemma AccurateAt.entry (H : AccurateAt o a T b) {m : ℕ} (hm : m < b.N) :
    ‖a m - lift (o.coeff b.k m)‖ ≤ 2 * (noise b.k:ℝ) := by
  have h : ‖encode (a m - lift (o.coeff b.k m))‖ ≤ (noise b.k:ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (noise_pos _).le).mpr
    intro i
    rw [map_sub,Pi.sub_apply,encode_apply,encode_apply,lift_sample,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact H.coeff _ hm _
  exact (le_of_eq (congrArg norm (decode_encode (a m - lift (o.coeff b.k m))).symm)).trans
    ((decode_norm _).trans (mul_le_mul_of_nonneg_left h (by norm_num)))

lemma AccurateAt.prefix (H : AccurateAt o a T b) {z : ℚ} (hz : |(z:ℝ)| ≤ 1) :
    ‖partialState a z b.N - lift (value o b z)‖ ≤ (b.extra:ℝ) := by
  rw [lift_value,partialState,partialState,← Finset.sum_sub_distrib,cast_extra]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Finset.range b.N, (2:ℝ) * (noise b.k:ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)).trans
        (H.entry (Finset.mem_range.mp hm))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

lemma AccurateAt.at_argument (H : AccurateAt o a T b) (D : DiskData v a)
    (hq : edgeBound b.l b.r < 1) {z : ℚ} (hz : |(z:ℝ)| ≤ edgeBound b.l b.r) :
    ‖v z - lift (value o b z)‖ ≤ (b.tail:ℝ)+b.extra := by
  rw [cast_tail]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (partialState a z b.N) _).trans
    (add_le_add (D.tail hz hq b.N) (H.prefix (hz.trans hq.le)))

lemma AccurateAt.clock (H : AccurateAt o a T b) (D : DiskData v a)
    (hq : edgeBound b.l b.r < 1) {z : ℚ} (hz : |(z:ℝ)| ≤ edgeBound b.l b.r) :
    |timeResidual T (v z) - (residual o b z:ℝ)| ≤ (margin o b:ℝ) := by
  have h₁ := residual_bound (o.time b.k) (H.at_argument D hq hz)
  have hv : |(v z).2.2| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (v z).2).trans ((norm_snd_le _).trans (D.bounded _ (hz.trans_lt hq)))
  have h₂ : |(T - o.time b.k) * (v z).2.2| ≤ (noise b.k:ℝ) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans H.time
  rw [cast_residual,cast_margin,show timeResidual T (v z) -
    timeResidual (o.time b.k) (lift (value o b z)) =
    (timeResidual (o.time b.k) (v z)-timeResidual (o.time b.k) (lift (value o b z))) -
      (T-o.time b.k)*(v z).2.2 by unfold timeResidual; ring]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

lemma AccurateAt.midpoint (H : AccurateAt o a T b) (D : DiskData v a)
    (hq : edgeBound b.l b.r < 1) {u : ℝ} (hl : (b.l:ℝ) < u) (hr : u < (b.r:ℝ)) :
    ‖v u - lift (midVector o b)‖ ≤ (b.radius:ℝ) := by
  have hm : |(b.mid:ℝ)| ≤ 1 := by
    rw [cast_mid]
    exact (midArg_le _ _).trans hq.le
  have hp := H.prefix hm
  rw [cast_mid] at hp
  rw [cast_radius]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (midState a b.l b.r b.N) _).trans
    (add_le_add (D.interval_error hl hr hq b.N) hp)

end Search

end ThreeBody.Space
