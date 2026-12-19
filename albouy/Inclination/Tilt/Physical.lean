module

public import Tilt.Newton

/-! Ordinary physical time on an open interval. Newton's equations give
all the smoothness needed for differentiation in the germ field. -/
@[expose] public section
noncomputable section
namespace Tilt
open Filter Set Topology
open scoped Matrix ContDiff

structure Physical (M : System) (I : Set ℝ) (q v : ℝ → Q ℝ) : Prop where
  open_time : IsOpen I
  interval : IsPreconnected I
  apart : ∀ t ∈ I, Apart (q t)
  first : ∀ t ∈ I, HasDerivAt q (v t) t
  second : ∀ t ∈ I, HasDerivAt v (M.accel (q t)) t

variable {M : System} {I : Set ℝ} {q v : ℝ → Q ℝ} {x : Q ℝ}

theorem cont_len {z : V ℝ} (h : z ≠ 0) {n : ℕ∞ω} : ContDiffAt ℝ n len z := by
  have t : ContDiffAt ℝ n (fun y : V ℝ => y ⬝ᵥ y) z := by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  change ContDiffAt ℝ n (fun y => len y) z
  simp only [len,root_real]
  exact t.sqrt (dot_pos h).ne'

theorem System.smooth (M : System) (h : Apart x) {n : ℕ∞ω} :
    ContDiffAt ℝ n M.accel x := by
  apply contDiffAt_pi.mpr
  intro i
  have a (j : Idx) : ContDiffAt ℝ n (fun y : Q ℝ =>
      (M.mass j * M.interaction y i j) • (y j-y i)) x := by
    by_cases ij : i=j
    · simp only [ij,sub_self,smul_zero]
      exact contDiffAt_const
    have neq : x i - x j ≠ 0 := sub_ne_zero.mpr (h i j ij)
    have k : ContDiffAt ℝ n (fun y : Q ℝ => len (y i-y j)) x :=
      (cont_len neq).comp (f:=fun y : Q ℝ => y i - y j) x (by fun_prop)
    have d : ContDiffAt ℝ n (fun y => M.interaction y i j) x :=
      contDiffAt_const.div (k.pow 3) (pow_ne_zero _ (len_pos neq).ne')
    exact (contDiffAt_const.mul d).smul (by fun_prop)
  simp only [System.accel, Fin.sum_univ_three]
  exact ((a 0).add (a 1)).add (a 2)

namespace Physical
variable (p : Physical M I q v)
include p

theorem differentiable : DifferentiableOn ℝ q I ∧ DifferentiableOn ℝ v I :=
  ⟨fun t h => (p.first t h).differentiableAt.differentiableWithinAt,
   fun t h => (p.second t h).differentiableAt.differentiableWithinAt⟩

theorem regular (n : ℕ) : ContDiffOn ℝ n q I ∧ ContDiffOn ℝ n v I := by
  obtain ⟨dq,dv⟩ := p.differentiable
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero,contDiffOn_zero]
    exact ⟨dq.continuousOn,dv.continuousOn⟩
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen p.open_time,
      contDiffOn_succ_iff_deriv_of_isOpen p.open_time]
    have ne : (k : ℕ∞ω) ≠ ω := by simp
    refine ⟨⟨dq,fun e => (ne e).elim,ih.2.congr (fun t h => (p.first t h).deriv)⟩,
      ⟨dv,fun e => (ne e).elim,?_⟩⟩
    have d : ContDiffOn ℝ k (M.accel ∘ q) I := fun t h =>
      ((M.smooth (p.apart t h)).comp t (ih.1.contDiffAt (p.open_time.mem_nhds h))).contDiffWithinAt
    exact d.congr (fun t h => (p.second t h).deriv)

theorem smooth {t : ℝ} (h : t ∈ I) :
    ContDiffAt ℝ ∞ q t ∧ ContDiffAt ℝ ∞ v t :=
  ⟨(contDiffOn_infty.mpr fun k => (p.regular k).1).contDiffAt (p.open_time.mem_nhds h),
   (contDiffOn_infty.mpr fun k => (p.regular k).2).contDiffAt (p.open_time.mem_nhds h)⟩

end Physical
end Tilt
