module

public import ThreeBody.ObliqueSpeedDifference

/-! # The two zero angular momenta force a comparison point -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Binary

variable {P Q : Branch} {a : ℝ → ℝ} {T ε s lam K L : ℝ}

def source (P Q : Branch) (t : ℝ) :=
  P.g t * P.S t - Q.g t * Q.S t * ratio P Q t

namespace Pair
variable (N : Pair P Q a T ε s lam K)
include N

lemma dSpin (ht : t ∈ Ioo 0 T) :
    HasDerivAt (P.H - Q.H) (ε^3 * a t^2 * source P Q t) t := by
  convert! (N.left.dH t ht).sub (N.right.dH t ht) using 1
  unfold source ratio
  ring

lemma source_zero : ∃ x ∈ Ioo 0 T, source P Q x = 0 := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (P.H-Q.H)
    (fun t => ε^3 * a t^2 * source P Q t) N.time (N.left.Hc.sub N.right.Hc)
    (fun _ h => N.dSpin h)
  rw [Pi.sub_apply,Pi.sub_apply,N.left.start,N.right.start,N.left.finish,N.right.finish,
    sub_self,zero_div] at he
  exact ⟨x,hx,(mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (pow_ne_zero 3 N.small.ne') (pow_ne_zero 2 (N.gap _ hx).1.ne'))⟩

lemma spin_sample (ht : t ∈ Ioo 0 T) :
    ∃ x ∈ Ioo t T, (P.H t - Q.H t) =
      -(ε^3 * a x^2 * source P Q x) * (T-t) := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (P.H-Q.H)
    (fun z => ε^3 * a z^2 * source P Q z) ht.2
    ((N.left.Hc.sub N.right.Hc).mono (Icc_subset_Icc_left ht.1.le))
    (fun _ h => N.dSpin ⟨ht.1.trans h.1,h.2⟩)
  rw [Pi.sub_apply,Pi.sub_apply,N.left.finish,N.right.finish,
    sub_self,eq_div_iff (sub_pos.mpr ht.2).ne'] at he
  exact ⟨x,hx,by linarith only [he]⟩

end Pair

namespace Bound
variable (N : Bound P Q a T ε s lam K L)
include N

lemma C_bound (ht : t ∈ Ioo 0 T) : |P.C t - Q.C t| ≤ L := by
  have hh := N.limit _ ht
  unfold delta at hh
  exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) <|
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) <|
      le_trans (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (sq_nonneg _))) hh

lemma source_error (ht : t ∈ Ioo 0 T) :
    |source P Q t - 3*lam*(P.C t - Q.C t)| ≤ lam*L + K^2 * clockCost s K * ε^3 * L := by
  have hl := N.grav
  have hj := (N.lipschitz _ ht).2.2.2.2.trans (mul_le_mul_of_nonneg_left (N.limit _ ht) hl.le)
  obtain ⟨_,hS,_,_,_,_,hg⟩ := N.right.bounds _ ht
  have ht' := prod_bound (prod_bound hg hS) (N.clock_bound ht)
  have hh := (abs_sub _ _).trans (add_le_add hj ht')
  convert! hh using 1
  · congr 1
    unfold source
    ring
  ring

lemma source_bound (ht : t ∈ Ioo 0 T) :
    |source P Q t| ≤ (4*lam + K^2 * clockCost s K) * L := by
  have hk := N.kpos
  have hs := N.strength
  have he := N.small
  have hl := N.grav
  have hn := N.nonneg
  have hv := clock_pos hs hk
  have hi := prod_bound (abs_of_pos (by positivity : 0 < 3*lam)).le (N.C_bound ht)
  have hh := (abs_add_le _ _).trans (add_le_add (N.source_error ht) hi)
  rw [sub_add_cancel] at hh
  apply hh.trans
  have ht' := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ K^2*clockCost s K) N.cube) hn
  linarith only [ht']

lemma spin_bound (ht : t ∈ Ioo 0 T) :
    |P.H t - Q.H t| ≤ spinCost s lam K * ε^3 * L * a t^2 := by
  obtain ⟨x,hx,he⟩ := N.spin_sample ht
  have hi : x ∈ Ioo 0 T := ⟨ht.1.trans hx.1,hx.2⟩
  have hm := N.a_decreases (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hi) hx.1.le
  have hh : |a x^2| ≤ a t^2 := (abs_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_pow_left₀ (N.gap _ hi).1.le hm 2)
  have hb := prod_bound (prod_bound (abs_of_pos (pow_pos N.small 3)).le hh)
    (N.source_bound hi)
  have hd : |T-t| ≤ K := (abs_of_pos (sub_pos.mpr ht.2)).trans_le
    ((sub_le_self _ ht.1.le).trans N.cap)
  rw [he]
  exact (prod_bound ((abs_neg _).trans_le hb) hd).trans_eq (by unfold spinCost; ring)

lemma witness : ∃ x ∈ Ioo 0 T, 3*lam*|P.C x - Q.C x| ≤
    lam*L + K^2 * clockCost s K * ε^3 * L := by
  obtain ⟨x,hx,hz⟩ := N.source_zero
  have hh := N.source_error hx
  have hl := N.grav
  rw [hz,zero_sub,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 3*lam)] at hh
  exact ⟨x,hx,hh⟩

end Bound

end Binary

end ThreeBody.Release.Oblique
