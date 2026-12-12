module

public import ThreeBody.Model
public import Mathlib.Tactic.Module

/-!
# A symmetric two by two form and the Newtonian force matrix

Columns x and y belong to physical space. A form acts on the two column
labels. Its evaluation on a pair of vectors sums its action over spatial rows.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace ThreeBody

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Form
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def X (P : Form) (x y : E) := P.a • x + P.b • y
def Y (P : Form) (x y : E) := P.b • x + P.c • y
def Q (P : Form) (x y : E) :=
  P.a * ‖x‖^2 + 2 * P.b * ⟪x,y⟫ + P.c * ‖y‖^2

def sq (P : Form) : Form :=
  ⟨P.a^2 + P.b^2, P.a*P.b + P.b*P.c, P.b^2 + P.c^2⟩

def flow (P L : Form) : Form :=
  ⟨-P.sq.a-L.a, -P.sq.b-L.b, -P.sq.c-L.c⟩

lemma eval_inner (P : Form) (x y : E) :
    P.Q x y = ⟪x,P.X x y⟫ + ⟪y,P.Y x y⟫ := by
  simp only [Q,X,Y,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm y x]
  ring

lemma sq_apply (P : Form) (x y : E) :
    P.sq.X x y = P.X (P.X x y) (P.Y x y) ∧
    P.sq.Y x y = P.Y (P.X x y) (P.Y x y) := by
  simp only [sq,X,Y]
  constructor <;> module

lemma sq_eval (P : Form) (x y : E) :
    P.sq.Q x y = ‖P.X x y‖^2 + ‖P.Y x y‖^2 := by
  rw [eval_inner, (sq_apply P x y).1, (sq_apply P x y).2]
  simp only [X,Y,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm y x,norm_add_sq_real, norm_smul, Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left]
  ring

lemma flow_eval (P L : Form) (x y : E) :
    (P.flow L).Q x y = -(‖P.X x y‖^2 + ‖P.Y x y‖^2) - L.Q x y := by
  rw [← P.sq_eval]
  unfold Q flow
  ring

lemma endpoint_expand (P : Form) (s : ℝ) (x y u v : E) :
    P.Q u v = s^2 * P.Q x y +
      2*s*(⟪P.X x y,u - s • x⟫ + ⟪P.Y x y,v - s • y⟫)
      + P.Q (u - s • x) (v - s • y) := by
  simp only [Q,X,Y,inner_add_left,inner_sub_left,inner_sub_right,norm_sub_sq_real,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm u x,
    real_inner_comm v y,real_inner_comm u y,real_inner_comm y x]
  ring

lemma square_bound (P : Form) (s : ℝ) (x y : E) :
    2*s * P.Q x y - s^2 * (‖P.X x y‖^2 + ‖P.Y x y‖^2) ≤ ‖x‖^2 + ‖y‖^2 := by
  rw [eval_inner, real_inner_comm (P.X x y) x, real_inner_comm (P.Y x y) y]
  linarith only [kinetic_square (P.X x y) x s, kinetic_square (P.Y x y) y s]

lemma cross_bound {s : ℝ} (h : 0 < s) (x y : E) (b : ℝ) :
    -s*b^2*‖x‖^2 - ‖y‖^2/s ≤ 2*b*⟪x,y⟫ := by
  have hh := kinetic_square x y (-s*b)
  field_simp
  linarith only [hh]

end Form

namespace Euler
variable {ι : Type*} [Fintype ι] (D : Euler ι)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sep (x y : E) (i : ι) := ‖x + D.z i • y‖
def lam (x y : E) (i : ι) := D.c i / D.sep x y i ^ 3
def force (x y : E) : Form :=
  ⟨∑ i, D.lam x y i, ∑ i, D.lam x y i * D.z i, ∑ i, D.lam x y i * D.z i ^ 2⟩

lemma force_eq (x y u v : E) :
    (D.force x y).Q u v = ∑ i, D.lam x y i * (D.sep u v i)^2 := by
  simp only [force, Form.Q, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sep,sq_dist]
  ring

lemma force_nonneg (x y u v : E) : 0 ≤ (D.force x y).Q u v := by
  rw [force_eq]
  apply Finset.sum_nonneg
  intro i _
  have H := D.pos i
  unfold lam sep
  positivity

lemma force_self {x y : E} (hr : D.Regular x y) : (D.force x y).Q x y = D.V x y := by
  rw [force_eq,V]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hr i
  unfold lam sep
  field_simp

def defect (x y u v : E) := 2*D.V u v - 3*D.V x y + (D.force x y).Q u v

lemma defect_sum (x y u v : E) :
    D.defect x y u v =
    ∑ i, (2*(D.c i/D.sep u v i) - 3*(D.c i/D.sep x y i)
      + D.lam x y i * D.sep u v i^2) := by
  simp only [defect,V,force_eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sep]

lemma defect_eq {x y u v : E} (hr : D.Regular x y) (hu : D.Regular u v) :
    D.defect x y u v = ∑ i,
      D.c i * (D.sep u v i - D.sep x y i)^2 * (D.sep u v i + 2*D.sep x y i) /
      (D.sep u v i * D.sep x y i ^ 3) := by
  rw [D.defect_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hx : 0 < D.sep x y i := hr i
  have hy : 0 < D.sep u v i := hu i
  unfold lam
  field_simp
  ring

lemma defect_nonneg {x y u v : E} (hr : D.Regular x y) (hu : D.Regular u v) :
    0 ≤ D.defect x y u v := by
  rw [D.defect_eq hr hu]
  apply Finset.sum_nonneg
  intro i _
  have hc := D.pos i
  have hx : 0 < D.sep x y i := hr i
  have hy : 0 < D.sep u v i := hu i
  positivity

lemma lengths_eq {x y u v : E} (hr : D.Regular x y) (hu : D.Regular u v)
    (hz : D.defect x y u v ≤ 0) (i : ι) : D.sep u v i = D.sep x y i := by
  by_contra hne
  apply (not_lt_of_ge hz)
  rw [D.defect_eq hr hu]
  apply Finset.sum_pos'
  · intro j _
    have hc := D.pos j
    have hx : 0 < D.sep x y j := hr j
    have hy : 0 < D.sep u v j := hu j
    positivity
  · refine ⟨i,Finset.mem_univ i,?_⟩
    have hc := D.pos i
    have hx : 0 < D.sep x y i := hr i
    have hy : 0 < D.sep u v i := hu i
    have h := sub_ne_zero.mpr hne
    positivity

lemma positive [Nonempty ι] {x y : E} (hr : D.Regular x y) : 0 < D.V x y :=
  Finset.sum_pos (fun i _ => div_pos (D.pos i) (hr i)) Finset.univ_nonempty

end Euler
end ThreeBody
