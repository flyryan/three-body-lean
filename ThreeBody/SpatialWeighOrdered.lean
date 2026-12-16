module

public import ThreeBody.SpatialWeighMatrix

/-! # Strict positivity even for obtuse triangles -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

variable {A B C x y z u v w p q r a b c : ℝ}

def cube (A : ℝ) := (Real.sqrt A)⁻¹ ^ 3

lemma cube_pos (ha : 0 < A) : 0 < cube A := by unfold cube; positivity

lemma cube_strict (hb : 0 < B) (ha : B < A) : cube A < cube B := by
  have hx : 0 < Real.sqrt B := Real.sqrt_pos.mpr hb
  have hi := one_div_lt_one_div_of_lt hx (Real.sqrt_lt_sqrt hb.le ha)
  rw [one_div,one_div] at hi
  unfold cube
  exact pow_lt_pow_left₀ hi (by positivity) (by decide)

lemma cube_anti (hb : 0 < B) (ha : B ≤ A) : cube A ≤ cube B := by
  rcases ha.eq_or_lt with rfl | h
  · exact le_rfl
  exact (cube_strict hb h).le

def weight (A B C : ℝ) := variation A B C (cube A) (cube B) (cube C)

/-- Recombine the two terms involving the longest and middle sides.
The identity is useful when one angle is obtuse. -/
lemma arranged (A B C x y z : ℝ) :
    variation A B C x y z =
      z*(A+B-C)*(x-y)^2 + 2*C*x*(y-z)^2 + (C+A-B)*(y-x)*(z^2-x*y) := by
  unfold variation
  ring

theorem ordered (hc : 0 < C) (hcb : C ≤ B) (hba : B ≤ A) (hca : C < A) :
    0 < weight A B C := by
  have hb := hc.trans_le hcb
  have ha := hb.trans_le hba
  have hx := cube_pos ha
  have hy := cube_pos hb
  have hz := cube_pos hc
  have hu := cube_anti hb hba
  have hv := cube_anti hc hcb
  have ht : 0 ≤ cube C ^ 2 - cube A * cube B := by
    rw [sq]
    exact sub_nonneg.mpr (mul_le_mul (hu.trans hv) hv hy.le hz.le)
  have hl : 0 < A+B-C := by linarith
  have hm : 0 < C+A-B := by linarith
  have hi := mul_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hu)) ht
  rw [weight,arranged]
  apply add_pos_of_pos_of_nonneg _ hi
  rcases hba.eq_or_lt with he|he
  · subst B
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr (cube_strict hc hca).ne)
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by positivity) hs)
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr (cube_strict hb he).ne)
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hs) (by positivity)

end ThreeBody.Space.Weighing
