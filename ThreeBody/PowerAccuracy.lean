module

public import ThreeBody.PowerRemainder
public import ThreeBody.PowerTimeCorrection

/-! # Uniform second-order comparisons along a changing track -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d x y z : ι → ℝ}
variable {s lam Tmax c : ℝ}

lemma rate_succ (P : Track) (s t : ℝ) (n : ℕ) :
    rate P s (n+1) t = rate P s n t * P.a t / Q P s t := by
  unfold rate
  rw [show n+1+2 = n+2+1 by omega, pow_succ (Q P s t) (n+2),pow_succ (P.a t) n]
  ring

namespace Family
variable (A : Family L p s lam Tmax d)
include A

lemma pos : ∀ᶠ i in L, 0 < (p i).ε := A.bounds.mono fun _ B => B.small

/-- A uniform O(ε³) comparison implies agreement through order two. -/
lemma cubic_bound {cap : ι → ℝ} (hb : Tendsto cap L (𝓝 c))
    (h : ∀ᶠ i in L, |y i - z i| ≤ (p i).ε^3 * cap i) :
    Matches L (fun i => (p i).ε) y z := by
  have hu := A.thin.mul hb
  rw [zero_mul] at hu
  unfold Matches
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h,A.pos] with i hi he
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos he 2),div_le_iff₀ (pow_pos he 2)]
  exact hi.trans_eq (by ring)

lemma weighted_tilt (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Matches L (fun i => (p i).ε)
      (fun i => (p i).a (x i)^2 * (p i).θ (x i))
      (fun i => (p i).a (x i)^2) := by
  let C := (2*(s+1)+1)*((3*lam+1)*Tmax) + rateCap s lam Tmax * Tmax
  have hh := (tendsto_const_nhds (x := C)).div A.lower_field A.strength.ne'
  apply A.cubic_bound hh
  filter_upwards [A.bounds,hx] with i B ht
  have hz := Ioo_subset_Icc_self ht
  have hn := mul_nonneg (sq_nonneg ((p i).a (x i))) (sub_nonneg.mpr (B.tilt _ hz).2)
  rw [← mul_sub_one,← neg_sub (1:ℝ) ((p i).θ (x i)),mul_neg,abs_neg,abs_of_nonneg hn,Pi.div_apply]
  exact (B.tilt_loss hz).trans_eq (mul_div_assoc _ C _)

lemma g_limit (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => (p i).g (x i)) L (𝓝 (3*lam)) := by
  have h₁ := A.tol.const_sub (3*lam)
  have h₂ := A.tol.const_add (3*lam)
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine h₁.squeeze' h₂ ?_ ?_
  · filter_upwards [A.bounds,hx] with i B ht
    exact (B.tide ht).1
  filter_upwards [A.bounds,hx] with i B ht
  exact (B.tide ht).2

lemma clock_end_match {n : ℕ} (K : Kernel n) :
    Matches L (fun i => (p i).ε)
      (fun i => K.clock s ((p i).u (p i).T)) (fun _ => K.value s) :=
  (Matches.of_cube A.thin A.pos (A.tail_zero K)).symm

lemma rates_match
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) s lam δ)
    (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
    (ha : Tendsto (fun i => (p i).a (x i)) L (𝓝 c)) (n : ℕ) :
    Matches L (fun i => (p i).ε)
      (fun i => rate (p i) s n (x i)) (fun i => (p i).a (x i)^n) := by
  have hq : Matches L (fun i => (p i).ε) (fun i => Q (p i) s (x i)) (fun _ => 1) :=
    Matches.of_cube A.thin A.pos (A.Q_change hc hx ha)
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Matches.of_cube A.thin A.pos (A.rate_change_limit hc hx ha)
  | succ n ih =>
    have h := (ih.mul_right ha).div_const_target hq (A.Q_limit hx) ((ha.pow n).mul ha) zero_lt_one
    simpa only [rate_succ,pow_succ,div_one] using h

end Family
end ThreeBody.Release.Power
