module

public import ExitTest.Gravity
public import Horizon.Compare

@[expose] public section
noncomputable section
namespace ExitTest

open Tilt Four Horizon Name Polynomial Set Filter Topology
variable {ι : Type}

/-- Physical readings at time t. -/
def actual (m : ι→ℝ) (q v : ℝ → Row ι ℝ) (u : Row ι ℝ) (t : ℝ) : Name ι → ℝ
  | time => t⁻¹
  | mass i => m i
  | U i k => atScale q t i k
  | Y i k => q t i k-t*u i k
  | W i k => t*(v t i k-u i k)
  | R i j => (len (atScale q t j-atScale q t i))⁻¹

variable [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

/-- The one-variable polynomial is in log t. -/
def boundary (m : ι→ℝ) (u b : Row ι ℝ) : Name ι → ℝ[X]
  | time => 0
  | mass i => C (m i)
  | U i k => C (u i k)
  | Y i k => C (b i k) - C (force m u i k) * X
  | W i k => - C (force m u i k)
  | R i j => C (len (u j-u i))⁻¹

lemma edge_pull (i : ι) (k : Idx) :
    MvPolynomial.aeval (boundary m u b) (pull i k) = C (force m u i k) := by
  simp only [pull,force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    map_sum,map_mul,map_pow,map_sub,MvPolynomial.aeval_X,boundary]

lemma actual_pull (i : ι) (k : Idx) (t : ℝ) :
    MvPolynomial.aeval (actual m q v u t) (pull i k) = force m (atScale q t) i k := by
  simp only [pull,force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    map_sum,map_mul,map_pow,map_sub,MvPolynomial.aeval_X,actual]

lemma edge_rule (i : Name ι) : derivative (boundary m u b i) =
    MvPolynomial.aeval (boundary m u b) (rule i) := by
  cases i <;> simp [rule,invTime,boundary,edge_pull]

omit [Fintype ι] in
lemma time_eval (m : ι → ℝ) (q v : ℝ → Row ι ℝ) (u : Row ι ℝ) (t : ℝ) :
    MvPolynomial.aeval (actual m q v u t) (invTime ι) = t⁻¹ :=
  MvPolynomial.aeval_X _ time

end ExitTest
