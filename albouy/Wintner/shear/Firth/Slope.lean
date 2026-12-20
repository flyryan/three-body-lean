module

public import Firth.Node

@[expose] public section
noncomputable section
namespace Firth
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset Strait
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}
variable {μ : ℝ}
open Chords

/-- Continuous continuation of t²(1-t)² times a signed inverse square,
    including at an endpoint collision. -/
def factor (r s t : ℝ) :=
  if r=0 then (1-t)^2*kick s
  else if s=0 then t^2*kick r else t^2*(1-t)^2*kick ((1-t)*r+t*s)

lemma scaling (a : ℝ) (e : 0<t) : t^2*kick (t*a) = kick a := by
  rw [kick,kick,abs_mul,abs_of_pos e,mul_inv_rev]
  field_simp

lemma factor_eq (r s : ℝ) (h : t∈Ioo (0:ℝ) 1) :
    factor r s t = t^2*(1-t)^2*kick ((1-t)*r+t*s) := by
  rw [factor]
  by_cases a : r=0
  · rw [ite_eq_left a,a,mul_zero,zero_add,mul_comm (t^2),mul_assoc,scaling _ h.1]
  rw [ite_eq_right a]
  by_cases b : s=0
  · rw [ite_eq_left b,b,mul_zero,add_zero,mul_assoc,scaling _ (sub_pos.mpr h.2)]
  rw [ite_eq_right b]

lemma factor_left (r s : ℝ) : factor r s 0 = if r=0 then kick s else 0 := by
  by_cases h:r=0
  · simp [factor,h]
  simp [factor,h]

lemma factor_right (r s : ℝ) : factor r s 1 = if s=0 then kick r else 0 := by
  by_cases h:r=0
  · simp [factor,h,kick_zero]
  by_cases g:s=0 <;> simp [factor,h,g]

lemma ordered_nonzero (e : α≠0) (f : γ≠0) (r : 0<α ↔ 0<γ)
    (t : ℝ) (a : t∈Icc (0:ℝ) 1) : (1-t)*α+t*γ≠0 := by
  have x := sub_nonneg.mpr a.2
  rcases a.1.eq_or_lt with l|l
  · subst t;simpa using e
  rcases lt_or_gt_of_ne e with n|n
  · have b : γ<0 := lt_of_le_of_ne (le_of_not_gt (mt r.mpr (not_lt_of_ge n.le))) f
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos x n.le)
      (mul_neg_of_pos_of_neg l b)).ne
  exact (add_pos_of_nonneg_of_pos (mul_nonneg x n.le) (mul_pos l (r.mp n))).ne'

lemma factor_cont (v : Node α β) (w : Node γ r) :
    ContinuousOn (factor (α-γ) (β-r)) (Icc 0 1) := by
  unfold factor
  by_cases e : α-γ=0
  · simp only [ite_eq_left e]
    fun_prop
  by_cases f : β-r=0
  · simp only [ite_eq_right e,ite_eq_left f]
    fun_prop
  simp only [ite_eq_right e,ite_eq_right f,kick]
  have c : 0<α-γ ↔ 0<β-r := by
    rw [sub_pos,sub_pos]
    constructor
    · intro l;exact lt_of_le_of_ne (w.sort v l) ((sub_ne_zero.mp f).symm)
    · intro l;exact lt_of_le_of_ne
        (le_of_not_gt (fun k=>l.not_ge (v.sort w k))) (sub_ne_zero.mp e).symm
  have d (t : ℝ) (h : t∈Icc (0:ℝ) 1) : |(1-t)*(α-γ)+t*(β-r)|≠0 :=
    abs_ne_zero.mpr (ordered_nonzero e f c t h)
  fun_prop (disch:=exact d _ (by assumption))

end Firth
