module

public import ThreeBody.BrakeAction
public import Mathlib.Algebra.QuadraticDiscriminant

/-! # A seminorm for comparing terminal triangles -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

def gauge (R : Form) (x y : E) := √(-R.Q x y)

lemma gauge_sq {R : Form} (hn : ∀ x y : E, R.Q x y ≤ 0) (x y : E) :
    gauge R x y ^ 2 = -R.Q x y := sq_sqrt (neg_nonneg.mpr (hn x y))

lemma gauge_add {R : Form} (hn : ∀ x y : E, R.Q x y ≤ 0) (x y u v : E) :
    gauge R (x+u) (y+v) ≤ gauge R x y + gauge R u v := by
  let b := R.Q (x+u) (y+v)-R.Q x y-R.Q u v
  have hd : discrim (R.Q x y) b (R.Q u v) ≤ 0 := by
    apply discrim_le_zero_of_nonpos
    intro s
    convert! hn (s • x + u) (s • y + v) using 1
    simp only [b,Form.Q,norm_add_sq_real,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have h : b^2 ≤ (2 * gauge R x y * gauge R u v)^2 := by
    rw [mul_pow,mul_pow,gauge_sq hn,gauge_sq hn]
    unfold discrim at hd
    nlinarith only [hd]
  have hx : 0 ≤ gauge R x y := sqrt_nonneg _
  have hu : 0 ≤ gauge R u v := sqrt_nonneg _
  apply le_of_sq_le_sq _ (add_nonneg hx hu)
  rw [gauge_sq hn,add_sq,gauge_sq hn,gauge_sq hn]
  have hb' := le_of_sq_le_sq (a := -b) (by rw [neg_sq];exact h)
    (show 0 ≤ 2*gauge R x y*gauge R u v by positivity)
  unfold b at hb'
  linarith only [hb']

theorem gauge_difference {R : Form} (hn : ∀ x y : E, R.Q x y ≤ 0) (x y u v : E) :
    |gauge R x y - gauge R u v| ≤ gauge R (x-u) (y-v) := by
  have hp := gauge_add hn (x-u) (y-v) u v
  have hm := gauge_add hn (u-x) (v-y) x y
  have hw : gauge R (u-x) (v-y) = gauge R (x-u) (y-v) := by
    rw [← neg_sub x u,← neg_sub y v]
    simp only [gauge,Form.Q,norm_neg,inner_neg_left,inner_neg_right,neg_neg]
  rw [sub_add_cancel,sub_add_cancel] at hp hm
  rw [hw] at hm
  rw [abs_le]
  constructor <;> linarith only [hp,hm]

end ThreeBody.Brake
