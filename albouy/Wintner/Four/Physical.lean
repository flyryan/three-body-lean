module

public import Four.Moving
public import Tilt.Transform

/-! Ordinary physical time on an open interval. Newton's equations give
all the smoothness needed for differentiation in the germ field. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
variable {ι : Type} [Fintype ι]
open Filter Set Topology
open scoped Matrix ContDiff

structure Physical (M : ι → ℝ) (I : Set ℝ) (q v : ℝ → Row ι ℝ) : Prop where
  mass : ∀ i, 0 < M i
  open_time : IsOpen I
  interval : IsPreconnected I
  apart : ∀ t ∈ I, Apart (q t)
  first : ∀ t ∈ I, HasDerivAt q (v t) t
  second : ∀ t ∈ I, HasDerivAt v (force M (q t)) t

variable {M : ι → ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {x : Row ι ℝ}

theorem smooth_force (M : ι → ℝ) (h : Apart x) {n : ℕ∞ω} :
    ContDiffAt ℝ n (force M) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  by_cases ij : j=i
  · simp only [ij,sub_self,smul_zero]
    exact contDiffAt_const
  have neq : x j - x i ≠ 0 := sub_ne_zero.mpr (h j i ij)
  have k : ContDiffAt ℝ n (fun y : Row ι ℝ => len (y j-y i)) x :=
    (cont_len neq).comp (f:=fun y : Row ι ℝ => y j - y i) x (by fun_prop)
  exact (contDiffAt_const.mul ((k.inv (len_pos neq).ne').pow 3)).smul (by fun_prop)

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
    have d : ContDiffOn ℝ k (force M ∘ q) I := fun t h =>
      ((smooth_force M (p.apart t h)).comp t (ih.1.contDiffAt (p.open_time.mem_nhds h))).contDiffWithinAt
    exact d.congr (fun t h => (p.second t h).deriv)

theorem smooth {t : ℝ} (h : t ∈ I) :
    ContDiffAt ℝ ∞ q t ∧ ContDiffAt ℝ ∞ v t :=
  ⟨(contDiffOn_infty.mpr fun k => (p.regular k).1).contDiffAt (p.open_time.mem_nhds h),
   (contDiffOn_infty.mpr fun k => (p.regular k).2).contDiffAt (p.open_time.mem_nhds h)⟩

end Physical
def motion (M : ι → ℝ) (z : Row ι ℝ × Row ι ℝ) := (z.2,force M z.1)

variable {r w : ℝ → Row ι ℝ} {u : ℝ}
theorem law (M : ι → ℝ) {x : Row ι ℝ × Row ι ℝ} (h : Apart x.1) :
    ContDiffAt ℝ 1 (motion M) x :=
  contDiffAt_snd.prodMk ((smooth_force M h).comp (f:=Prod.fst) x contDiffAt_fst)

theorem Physical.unique (a : Physical M I q v) (b : Physical M I r w)
    (hu : u ∈ I) (e : q u = r u) (s : v u = w u) :
    ∀ t ∈ I, q t = r t ∧ v t = w t := by
  have eq := autonomous_unique (F:=motion M) (a:=fun t => (q t,v t)) (b:=fun t => (r t,w t))
    a.open_time a.interval (fun t h => (a.first t h).prodMk (a.second t h))
    (fun t h => (b.first t h).prodMk (b.second t h))
    (fun t h => law M (a.apart t h)) hu (Prod.ext e s)
  exact fun t h => ⟨congrArg Prod.fst (eq h),congrArg Prod.snd (eq h)⟩

end Four
