module

public import ThreeBody.SpaceRaritySpecial

/-! # Two nonzero projection polynomials for every inner mass split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Polynomial Turning

def major (k : ℝ) : ℝ := 141328*k^2-165892*k+112657

lemma major_pos (k : ℝ) : 0<major k := by
  unfold major
  nlinarith only [sq_nonneg (141328*k-82946)]

lemma sweep_zero (k : ℝ) :
    atParam (sweep k) 0 =
      C (-377779342500000*k^3)*Polynomial.X^2 +
      C (5579173687500000*k^3)*Polynomial.X + C (99018612000000000*k^3) := by
  apply Polynomial.funext
  intro y
  rw [sweep_eval]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  unfold moving row4 row5 row6 row7 wide thin det
  ring

set_option maxHeartbeats 2500000 in
lemma steady_zero (k : ℝ) :
    atParam (steady k) 0 =
      C (-1379762471587500000*k^3*major k)*Polynomial.X^3 +
      C (3342841210020312000000000*k^5-1693322017576780500000000*k^4+
         1789077533104953000000000*k^3)*Polynomial.X^2 +
      C (20693778919173360000000000*k^5-68148394507483290000000000*k^4+
         50860759174189965000000000*k^3)*Polynomial.X +
      C (-191019497715446400000000000*k^5-294052274736620400000000000*k^4+
         242535886226033400000000000*k^3) := by
  apply Polynomial.funext
  intro y
  rw [steady_eval]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  unfold quiet row8 wide thin det major
  ring

variable {k : ℝ}

lemma sweep_degree (hk : 0<k) : (atParam (sweep k) 0).natDegree=2 := by
  rw [sweep_zero,natDegree_quadratic]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hk.ne')

lemma steady_degree (hk : 0<k) : (atParam (steady k) 0).natDegree=3 := by
  rw [steady_zero,natDegree_cubic]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk.ne')) (major_pos k).ne'

/-- The primary polynomial has dropped from degree four to degree
one on this slice. The other polynomial retains its full degree. -/
lemma regular {g : ℝ[X][X]} {n : ℕ} (hk : 1<k)
    (hn : 0<n) (hg : (atParam g 0).natDegree=n)
    (he : eval (-60/7) (atParam g 0) ≠ 0) :
    resultant (primary k) g 4 n ≠ 0 := by
  have hf : (atParam (primary k) 0).natDegree ≤ 1 := by
    rw [primary_zero]
    exact natDegree_mul_le.trans (by simp)
  have hc : (atParam g 0).coeff n ≠ 0 := by
    rw [←hg,coeff_natDegree,leadingCoeff_ne_zero]
    intro h
    rw [h,natDegree_zero] at hg
    omega
  have hl : strength k ≠ 0 := by
    unfold strength
    have : 0<4*k-3 := by linarith only [hk]
    positivity
  have ho : eval 0 (resultant (primary k) g 4 n) ≠ 0 := by
    rw [resultant_at,show 4=1+3 from rfl,resultant_add_left_deg _ _ 1 n 3 hf,
      primary_zero,resultant_C_mul_left,resultant_X_sub_C_left _ _ _ hg.le]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc))
      (mul_ne_zero (pow_ne_zero _ hl) he)
  exact fun h => ho (by rw [h,eval_zero])

lemma sweep_regular (hk : 1<k) : resultant (primary k) (sweep k) 4 2≠0 := by
  have hk₀ := zero_lt_one.trans hk
  apply regular hk (by decide) (sweep_degree hk₀)
  rw [sweep_value]
  positivity

lemma steady_regular (hk : 1<k) : resultant (primary k) (steady k) 4 3≠0 := by
  have hk₀ := zero_lt_one.trans hk
  apply regular hk (by decide) (steady_degree hk₀)
  rw [steady_value]
  positivity

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
