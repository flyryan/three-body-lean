module

public import ExitTest.Charts

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Name Polynomial Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

variable (s : Separate m I q v u)
include s

lemma speed_rate (i : ι) (k : Idx) :
    Quick 1 (fun t => t*(v t i k-u i k) - -force m u i k) :=
  ((s.slope_at i k).next (s.forces 1 i k).ready).rate (s.slope_at i k).limit.2

lemma offset_rate (d : Gives m q u b) (i : ι) (k : Idx) :
    Quick 1 (fun t => q t i k - t*u i k -
      (C (b i k)-C (force m u i k)*X).eval (Real.log t)) := by
  have a := s.slope_at i k
  have y := a.offset (s.forces 1 i k).quick (s.forces 1 i k).ready
  have r : Tendsto (intercept (fun t=>q t i k) (fun t=>v t i k) (force m u i k))
      atTop (𝓝 (b i k - -force m u i k)) := by
    refine ((d i k).sub a.limit.2).congr' (Eventually.of_forall fun t => ?_)
    unfold intercept
    ring
  refine ((y.rate r).add (speed_rate s i k)).congr (Eventually.of_forall fun t => ?_)
  simp only [intercept,eval_sub,eval_mul,eval_C,eval_X]
  ring

lemma length_rate (i j : ι) : Quick 1
    (fun t => (len (atScale q t j-atScale q t i))⁻¹ - (len (u j-u i))⁻¹) := by
  by_cases e : j=i
  · subst j
    simp [Quick]
  have a:=sub_ne_zero.mpr (s.away j i e)
  have g:=known_len (X:=fun t=>atScale q t j-atScale q t i) (n:=0)
    (fun k=>(s.positions 0 j k).sub (s.positions 0 i k)) a
  exact (g.inv (len_pos a).ne').quick

lemma leading (d : Gives m q u b) (i : Name ι) :
    Lead (fun t => actual m q v u t i) (boundary m u b i) := by
  cases i with
  | time =>
    apply Lead.quick
    have h:= (Horizon.beats 1 (show 0<(1/2:ℝ) by norm_num))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t e
    simp only [actual,boundary,eval_zero,eval_one,sub_zero,pow_one,←Real.sqrt_eq_rpow]
    field_simp
    rw [Real.sq_sqrt e.le]
  | mass i => exact Lead.fixed _
  | U i k => exact Lead.saved (s.positions 0 i k).quick
  | R i j => exact Lead.saved (length_rate s i j)
  | Y i k => exact Lead.quick (offset_rate s d i k)
  | W i k =>
    rw [boundary,←map_neg]
    exact Lead.saved (speed_rate s i k)

end ExitTest
