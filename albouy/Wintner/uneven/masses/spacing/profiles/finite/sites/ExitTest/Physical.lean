module

public import ExitTest.Position

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Name Polynomial Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

variable (s : Separate m I q v u)

lemma motion (d : Gives m q u b) (e : Separate m I q v u) :
    Track rule (actual m q v u) (boundary m u b) where
  matchAt := leading e d
  edge := edge_rule
  drift i := by
    filter_upwards [e.late,eventually_gt_atTop 0] with t f z
    cases i with
    | time =>
      simp only [rule,map_neg,time_eval,actual]
      convert (hasDerivAt_id' t).fun_inv z.ne' using 1
      field_simp
    | mass j =>
      simp only [rule,map_zero,zero_div,actual]
      exact hasDerivAt_const _ _
    | U j k =>
      rw [rule,map_mul,time_eval]
      simp only [gap,map_sub,MvPolynomial.aeval_X,actual]
      exact spot_d e f z j k
    | Y j k =>
      simp only [rule,MvPolynomial.aeval_X,actual]
      convert (hasDerivAt_pi.mp (hasDerivAt_pi.mp (e.run.first t f) j) k).fun_sub
        ((hasDerivAt_id' t).mul_const (u j k)) using 1
      field_simp
    | W j k =>
      rw [rule,map_add,actual_pull,MvPolynomial.aeval_X]
      simp only [actual]
      convert (hasDerivAt_id' t).fun_mul
        ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (e.run.second t f) j) k).sub_const (u j k)) using 1
      rw [←force_scale q m j k z]
      field_simp
    | R i j => exact inverse_rate e f z i j

def agrees (p : Algebraic ι) (m : ι → ℝ) (u b : Row ι ℝ) :=
  MvPolynomial.aeval (boundary m u b) p=0

include s
theorem decide_tail (d : Gives m q u b) {p : Algebraic ι}
    (r : Route (action ι) (invTime ι) p) :
    (∀ᶠ t in atTop, MvPolynomial.aeval (actual m q v u t) p=0) ↔
      ∀ i ≤ r.top, agrees (r.member i) m u b :=
  r.exact_test ((motion d s).asModel (Eventually.of_forall (time_eval m q v u)))

end ExitTest
