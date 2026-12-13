module

public import ThreeBody.TwoNegative
public import ThreeBody.PhysicalDuration
public import ThreeBody.Scalene

/-! # Exact physical inputs for the masses 17, 26 and 41 -/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody.Unequal
open Scalene (Plane xy)
open Sundman

def M : Masses := ⟨17,26,41,1/378,by norm_num,by norm_num,by norm_num,by norm_num⟩
def Q : Bodies Plane := (xy 0 0,xy 1 0,xy (3/5) (7/10))

theorem geometry :
    triangle Q ∧ ‖Q.2.1-Q.1‖^2 = 1 ∧ ‖Q.2.2-Q.2.1‖^2 = 13/20 ∧
    ‖Q.2.2-Q.1‖^2 = 17/20 ∧ M.spread Q = 34547/1680 ∧ M.areaGram Q = 63427/600 := by
  simp only [triangle,Variational.independent,Masses.areaGram,Masses.spread,Masses.relative,
    leftGap,rightGap,Q,xy,M,Masses.total,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
    Real.inner_apply,Fin.sum_univ_succ]
  norm_num

lemma size : M.spread Q = 34547/1680 := geometry.2.2.2.2.1

lemma area : M.areaGram Q = 63427/600 := geometry.2.2.2.2.2

lemma binding : 6.6 < M.binding Q := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := geometry
  have ha : ‖Q.2.1-Q.1‖ = 1 := by nlinarith only [norm_nonneg (Q.2.1-Q.1),h₁]
  have hb : 0 < ‖Q.2.2-Q.2.1‖ := by nlinarith only [norm_nonneg (Q.2.2-Q.2.1),h₂]
  have hc : 0 < ‖Q.2.2-Q.1‖ := by nlinarith only [norm_nonneg (Q.2.2-Q.1),h₃]
  have hd : ‖Q.2.2-Q.2.1‖ ≤ 0.81 := by nlinarith only [h₂]
  have he : ‖Q.2.2-Q.1‖ ≤ 0.93 := by nlinarith only [h₃]
  have hu := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/378*26*41) hb hd
  have hv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/378*17*41) hc he
  rw [Masses.binding,ha]
  simp only [M]
  linarith only [hu,hv]

theorem scale : kappa M ^ 2 = 42875/48 := by
  have hw : weight M = 105/4 := by norm_num [weight,M,Masses.total]
  rw [kappa,mul_pow,sq_sqrt (weight_pos M).le,hw]
  norm_num [M,Masses.total]

theorem normalized :
    (35/8*√(M.spread Q)/kappa M)^2 = 34547/78400 := by
  rw [div_pow,mul_pow,sq_sqrt (Placement.size_pos M ⟨Q,geometry.1⟩).le,scale,size]
  norm_num

lemma size_test : 35/8*√(M.spread Q) ≤ Arc.ratio*kappa M := by
  apply (div_le_iff₀ (kappa_pos M)).mp
  refine le_trans ?_ Arc.ratio_range.1.le
  exact le_of_sq_le_sq (by rw [normalized]; norm_num) (by norm_num)

def C := Arc.reference M (by norm_num : (0:ℝ) < 35/8)
def θ : ℝ := π/2 + 0.334

theorem clock_scale : 1.1547 < C.a/C.l ∧ C.a/C.l < 1.155 := by
  have he : (C.a/C.l)^2 = 4/3 := by
    rw [div_pow]
    simp only [C,Arc.reference,div_pow,scale,sq_sqrt (by norm_num : (0:ℝ) ≤ 2*(35/8))]
    norm_num
  have hp := div_pos C.axis C.speed
  constructor <;> nlinarith only [he,hp]

lemma angle : θ ∈ Ioo 0 π := by
  unfold θ
  constructor <;> linarith only [pi_gt_three]

theorem radius : M.spread Q ≤ C.radius θ ^ 2 := by
  have hh : 0.66385 ≤ (1 - cos θ)/2 := by
    rw [θ,cos_add,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul]
    linarith only [Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.334)]
  have hl : 35/8*√(M.spread Q)/kappa M ≤ (1 - cos θ)/2 :=
    le_trans (le_of_sq_le_sq (by rw [normalized]; norm_num) (by norm_num)) hh
  have hr : √(M.spread Q) ≤ C.radius θ := by
    have hf := (div_le_iff₀ (kappa_pos M)).mp hl
    unfold C Arc.radius
    simp only [Arc.reference]
    field_simp at hf ⊢
    linarith only [hf]
  simpa only [sq_sqrt (Placement.size_pos M ⟨Q,geometry.1⟩).le] using
    pow_le_pow_left₀ (sqrt_nonneg _) hr 2

theorem times : C.elapsed θ < 1.11 ∧ 6.145 < C.period-C.elapsed θ ∧
    C.period/4 < 6.145 ∧ 1.11 < 3*C.period/4 := by
  rw [Arc.half_period,Arc.elapsed_pi,Arc.elapsed,θ,sin_add,sin_pi_div_two,cos_pi_div_two,zero_mul,one_mul,add_zero]
  have hc := Real.one_sub_sq_div_two_le_cos (x := 0.334)
  have hp := div_pos C.axis C.speed
  have h₁ := mul_lt_mul_of_pos_left pi_gt_d4 hp
  have h₂ := mul_lt_mul_of_pos_left pi_lt_d4 hp
  have h₃ := mul_le_mul_of_nonneg_left hc hp.le
  obtain ⟨hl,hu⟩ := clock_scale
  constructor
  · linarith only [h₂,h₃,hu]
  exact ⟨by linarith only [h₁,h₃,hl],by linarith only [h₂,hu],by linarith only [h₁,hl]⟩

end ThreeBody.Unequal
