module

public import ThreeBody.Eject

/-! # The disk records the ratios of the three labeled squared distances -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

open Shapes
namespace Uniform
variable {U : Units} {T S t : ℝ} {q v : ℝ → Bodies E}

def d12 (Q : Bodies E) := ‖Q.2.1-Q.1‖^2
def d23 (Q : Bodies E) := ‖Q.2.2-Q.2.1‖^2
def d13 (Q : Bodies E) := ‖Q.2.2-Q.1‖^2
def sumSq (Q : Bodies E) := d12 Q + d23 Q + d13 Q

/-- An observable depending only on the ratios of the squared side lengths.
No choice of orientation enters this formula. -/
def view (Q : Bodies E) : DiskPoint :=
  (3*d13 Q/(2*sumSq Q),Real.sqrt 3*(d23 Q-d12 Q)/(2*sumSq Q))

def sameShape (Q R : Bodies E) :=
  d12 Q/sumSq Q = d12 R/sumSq R ∧ d23 Q/sumSq Q = d23 R/sumSq R ∧
    d13 Q/sumSq Q = d13 R/sumSq R

def equilateral (Q : Bodies E) := d12 Q = d23 Q ∧ d23 Q = d13 Q

omit [InnerProductSpace ℝ E] in
lemma view_normalize (Q : Bodies E) :
    view Q = ((3/2)*(d13 Q/sumSq Q),
      (Real.sqrt 3/2)*(d23 Q/sumSq Q-d12 Q/sumSq Q)) := by
  unfold view
  apply Prod.ext <;> simp only [div_eq_mul_inv,mul_inv] <;> ring

omit [InnerProductSpace ℝ E] in
lemma ratios (Q : Bodies E) (hQ : 0 < sumSq Q) :
    d12 Q/sumSq Q + d23 Q/sumSq Q + d13 Q/sumSq Q = 1 := by
  rw [←add_div,←add_div,div_eq_iff hQ.ne',one_mul]
  rfl

omit [InnerProductSpace ℝ E] in
theorem shape_iff {Q R : Bodies E} (hQ : 0 < sumSq Q) (hR : 0 < sumSq R) :
    view Q = view R ↔ sameShape Q R := by
  rw [view_normalize,view_normalize,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b⟩
    have h := mul_left_cancel₀ (by positivity : Real.sqrt 3/2 ≠ 0) b
    unfold sameShape
    refine ⟨?_,?_,?_⟩ <;> linarith only [a,h,ratios Q hQ,ratios R hR]
  rintro ⟨ha,hb,hc⟩
  rw [ha,hb,hc]
  exact ⟨rfl,rfl⟩

omit [InnerProductSpace ℝ E] in
lemma pole_iff {Q : Bodies E} (hQ : 0 < sumSq Q) : view Q = pole ↔ equilateral Q := by
  rw [view,pole,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b⟩
    rw [div_eq_iff (show 2*sumSq Q ≠ 0 by positivity)] at a b
    rw [zero_mul,mul_eq_zero,or_iff_right (by positivity : Real.sqrt 3 ≠ 0)] at b
    unfold sumSq at a
    constructor <;> linarith only [a,b]
  rintro ⟨h,k⟩
  have hd : 0 < d13 Q := by unfold sumSq at hQ; linarith only [hQ,h,k]
  simp only [sumSq,h,k,sub_self,mul_zero,zero_div,and_true]
  field_simp
  ring

lemma side_sum (Q : Bodies E) :
    sumSq Q = 3*(‖(basis.project Q).1‖^2+‖(basis.project Q).2‖^2) := by
  rw [←reference.spread_eq represents]
  simp only [Masses.spread,Masses.relative,reference,Outer.bodies,Masses.total,
    real_inner_self_eq_norm_sq,sumSq,d12,d23,d13]
  ring

lemma project_sides (Q : Bodies E) :
    d13 Q = 2*‖(basis.project Q).1‖^2 ∧
    Real.sqrt 3*(d23 Q-d12 Q) = 6*⟪(basis.project Q).1,(basis.project Q).2⟫ := by
  have ha : basis.A = basis.a := Outer.A _ _
  have hb : basis.B = basis.a := ha
  have h1 : basis.a^2 = 1/2 := by
    change (1/Real.sqrt 2)^2 = 1/2
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),one_pow]
  have hd : basis.d^2 = 1/3 := by
    simpa only [basis,show (1:ℝ)+2 = 3 by norm_num] using
      Outer.d (m := 1) (G := 1/Real.sqrt 2) one_pos (by positivity)
  have he : Real.sqrt 3 = 3*basis.d := by
    have hp := basis.dpos
    rw [←Real.sqrt_sq (by positivity : 0 ≤ 3*basis.d),mul_pow,hd]
    norm_num
  have hx : (basis.project Q).1 = basis.a • (leftGap Q+rightGap Q) := by
    simp [Gaps.project,Gaps.x,ha,hb,smul_add]
  have hy : (basis.project Q).2 = (basis.d*basis.a) • (rightGap Q-leftGap Q) := by
    simp [Gaps.project,Gaps.y,show basis.b = basis.a by rfl,smul_sub,mul_smul]
  rw [hx,hy]
  constructor
  · rw [gap_sum,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,h1,d13]
    ring
  change Real.sqrt 3 * (‖rightGap Q‖^2-‖leftGap Q‖^2) = _
  rw [he,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_sub_right,
    inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm (leftGap Q) (rightGap Q)]
  linear_combination -6*basis.d*(‖rightGap Q‖^2-‖leftGap Q‖^2)*h1

theorem view_project (Q : Bodies E) :
    view Q =
      (‖(basis.project Q).1‖^2/(‖(basis.project Q).1‖^2+‖(basis.project Q).2‖^2),
       ⟪(basis.project Q).1,(basis.project Q).2⟫/
         (‖(basis.project Q).1‖^2+‖(basis.project Q).2‖^2)) := by
  rw [view,side_sum,(project_sides Q).1,(project_sides Q).2]
  apply Prod.ext <;> simp only [div_eq_mul_inv,mul_inv] <;> ring

lemma sum_pos {Q : Bodies E} (h : triangle Q) : 0 < sumSq Q := by
  rw [side_sum]
  exact mul_pos (by norm_num) ((basis.triangle_iff Q).mpr h).size

end Uniform

end ThreeBody
