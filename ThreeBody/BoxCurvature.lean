module

public import ThreeBody.BoxBounds

/-! # Bounding the second derivative using only distances and speeds -/
@[expose] public section
noncomputable section
open Set Metric
open scoped RealInnerProductSpace
namespace ThreeBody.Release.Box
open ThreeBody.Uniform
open Scalene (Plane)
variable {Q V : Bodies Plane}

theorem formula (Q V : Bodies Plane) :
    curvature masses Q V = 2*gap V +
      (-4*d12 Q+2*d13 Q-2*d23 Q)/‖Q.2.1-Q.1‖^3 +
      (-3*d12 Q+5*d13 Q+3*d23 Q)/‖Q.2.2-Q.1‖^3 +
      (-5*d12 Q+5*d13 Q-d23 Q)/‖Q.2.2-Q.2.1‖^3 := by
  have hb : Q.2.2-Q.2.1 = (Q.2.2-Q.1)-(Q.2.1-Q.1) := by abel
  unfold curvature rate Round.r12 Round.r13 leftGap Masses.accel pull d12 d13 d23 masses
  rw [hb]
  generalize Q.2.1-Q.1 = u, Q.2.2-Q.1 = w
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,inner_neg_right,
    real_inner_self_eq_norm_sq,real_inner_comm w u,norm_sub_sq_real,div_eq_mul_inv]
  ring

lemma speed_gap (h : (Q,V) ∈ region) : 2*gap V ∈ Icc (-1/10^5) (1/10^5) := by
  obtain ⟨a,b,c⟩ := (component_bounds h).2
  have h₁ : ‖V.2.1-V.1‖ ≤ 1/500 := (norm_sub_le _ _).trans (by linarith)
  have h₂ : ‖V.2.2-V.1‖ ≤ 1/500 := (norm_sub_le _ _).trans (by linarith)
  unfold gap d12 d13
  constructor <;> linarith only [sq_nonneg ‖V.2.1-V.1‖,sq_nonneg ‖V.2.2-V.1‖,
    pow_le_pow_left₀ (norm_nonneg _) h₁ 2,pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

lemma quotient_neg {x y a b c d : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (hb : b < 0) (hc : 0 < c) : x/y ∈ Icc (a/c) (b/d) := by
  have ha := hx.1.trans_lt (hx.2.trans_lt hb)
  have hp := hc.trans_le hy.1
  have hd := hp.trans_le hy.2
  constructor
  · rw [div_le_div_iff₀ hc hp]
    exact (mul_le_mul_of_nonpos_left hy.1 ha.le).trans (mul_le_mul_of_nonneg_right hx.1 hc.le)
  rw [div_le_div_iff₀ hp hd]
  exact (mul_le_mul_of_nonneg_right hx.2 hd.le).trans (mul_le_mul_of_nonpos_left hy.2 hb.le)

lemma quotient_pos {x y a b c d : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (ha : 0 < a) (hc : 0 < c) : x/y ∈ Icc (a/d) (b/c) := by
  have hb := (ha.trans_le hx.1).trans_le hx.2
  have hp := hc.trans_le hy.1
  have hd := hp.trans_le hy.2
  constructor
  · rw [div_le_div_iff₀ hd hp]
    exact (mul_le_mul_of_nonneg_left hy.2 ha.le).trans (mul_le_mul_of_nonneg_right hx.1 hd.le)
  rw [div_le_div_iff₀ hp hc]
  exact (mul_le_mul_of_nonneg_right hx.2 hc.le).trans (mul_le_mul_of_nonneg_left hy.1 hb.le)

theorem bending (h : (Q,V) ∈ region) : curvature masses Q V ∈ Icc (8/100) (17/100) := by
  obtain ⟨a,c,b⟩ := squares h
  obtain ⟨x,y,z⟩ := cubes h
  have ha : -4*d12 Q+2*d13 Q-2*d23 Q ∈ Icc (-123) (-121) := by
    constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]
  have hc : -3*d12 Q+5*d13 Q+3*d23 Q ∈ Icc 157 159 := by
    constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]
  have hb : -5*d12 Q+5*d13 Q-d23 Q ∈ Icc (-37) (-35) := by
    constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]
  have h₁ := quotient_neg ha x (by norm_num) (by norm_num)
  have h₂ := quotient_pos hc y (by norm_num) (by norm_num)
  have h₃ := quotient_neg hb z (by norm_num) (by norm_num)
  have h₄ := speed_gap h
  rw [formula]
  constructor
  · linarith only [h₁.1,h₂.1,h₃.1,h₄.1]
  linarith only [h₁.2,h₂.2,h₃.2,h₄.2]

end ThreeBody.Release.Box
