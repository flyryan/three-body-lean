module

public import ThreeBody.OrderBox

/-! # Uniform separation and speed bounds for a specific Newtonian release -/
@[expose] public section
noncomputable section
open Set Metric
open scoped RealInnerProductSpace NNReal
namespace ThreeBody.Release.Box
open ThreeBody.Uniform
open Scalene (Plane)
variable {Q V : Bodies Plane}

lemma power_range {x a b c d : ℝ} {n : ℕ} (hx : x ∈ Icc a b)
    (ha : 0 ≤ a) (hc : c ≤ a^n) (hd : b^n ≤ d) : x^n ∈ Icc c d :=
  ⟨hc.trans (pow_le_pow_left₀ ha hx.1 n),(pow_le_pow_left₀ (ha.trans hx.1) hx.2 n).trans hd⟩

lemma squares (h : (Q,V) ∈ region) :
    d12 Q ∈ Icc (25-3/100) (25+3/100) ∧
    d13 Q ∈ Icc (25-3/100) (25+3/100) ∧
    d23 Q ∈ Icc (36-3/100) (36+3/100) := by
  obtain ⟨ha,hc,hb⟩ := lengths_near h
  unfold d12 d13 d23
  exact ⟨power_range ha (by norm_num) (by norm_num) (by norm_num),
    power_range hc (by norm_num) (by norm_num) (by norm_num),
    power_range hb (by norm_num) (by norm_num) (by norm_num)⟩

lemma cubes (h : (Q,V) ∈ region) :
    ‖Q.2.1-Q.1‖^3 ∈ Icc 124 126 ∧ ‖Q.2.2-Q.1‖^3 ∈ Icc 124 126 ∧
    ‖Q.2.2-Q.2.1‖^3 ∈ Icc 215 217 := by
  obtain ⟨ha,hc,hb⟩ := lengths_near h
  exact ⟨power_range ha (by norm_num) (by norm_num) (by norm_num),
    power_range hc (by norm_num) (by norm_num) (by norm_num),
    power_range hb (by norm_num) (by norm_num) (by norm_num)⟩

lemma rank (h : (Q,V) ∈ region) : triangle Q := by
  obtain ⟨ha,hc,hb⟩ := squares h
  have hx : d13 Q = d12 Q + 2*⟪leftGap Q,rightGap Q⟫ + d23 Q := by
    unfold d13
    rw [← gap_sum,norm_add_sq_real]
    rfl
  have hw : ⟪leftGap Q,rightGap Q⟫ ∈ Icc (-19) (-17) := by
    constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2,hb.1,hb.2,hx]
  change 0 < d12 Q*d23 Q-⟪leftGap Q,rightGap Q⟫^2
  have hh := mul_le_mul ha.1 hb.1 (by norm_num) ((show (0:ℝ) ≤ 25-3/100 by norm_num).trans ha.1)
  nlinarith only [hh,hw.1,hw.2]

lemma longest (h : (Q,V) ∈ region) : Extreme 1 Q := by
  obtain ⟨ha,hc,hb⟩ := squares h
  constructor <;> linarith only [ha.2,hc.2,hb.1]

lemma small_force {x : Plane} (h : 4 ≤ ‖x‖) : ‖pull x‖ ≤ 1/16 := by
  have hp : 0 < ‖x‖ := by linarith
  rw [pull,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) hp.le]

lemma acceleration (h : (Q,V) ∈ region) : ‖masses.accel Q‖ ≤ 1/2 := by
  obtain ⟨ha,hc,hb⟩ := lengths_near h
  have h₁ := small_force ((show (4:ℝ) ≤ 5-1/500 by norm_num).trans ha.1)
  have h₂ := small_force ((show (4:ℝ) ≤ 5-1/500 by norm_num).trans hc.1)
  have h₃ := small_force ((show (4:ℝ) ≤ 6-1/500 by norm_num).trans hb.1)
  simp only [Masses.accel,masses,one_smul,Prod.norm_def,max_le_iff]
  refine ⟨(norm_add_le _ _).trans ?_,(norm_sub_le _ _).trans ?_,(norm_sub_le _ _).trans ?_⟩ <;>
    norm_num [norm_smul] <;> linarith only [h₁,h₂,h₃]

lemma field_bound (h : (Q,V) ∈ region) : ‖field masses (Q,V)‖ ≤ 1/2 := by
  rw [field,Prod.norm_def,max_le_iff]
  refine ⟨?_,acceleration h⟩
  obtain ⟨a,b,c⟩ := (component_bounds h).2
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨by linarith,by linarith,by linarith⟩

end ThreeBody.Release.Box
