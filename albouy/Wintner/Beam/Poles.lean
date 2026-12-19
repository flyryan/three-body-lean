module

public import Beam.Radial

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}

def bar (r : ℝ) : ℝ[X] := 1-X*C r

lemma bar_power (r : ℝ) : (bar r : ps) = factor r := by
  simp [bar,factor]
  exact mul_comm _ _

open scoped Classical
variable {S : Finset ℝ} {f : ℝ → ℝ}

lemma cleared (e : ∑ i∈S, inverse i^3 * pc (f i)=0) :
    ∑ i∈S, C (f i) * ∏ j ∈ S.erase i,bar j ^ 3=0 := by
  apply Polynomial.coe_injective (R:=ℝ)
  rw [←to_series,←to_series,map_sum,map_zero,←mul_zero (∏ j∈S, factor j ^3),←e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul, map_prod, to_series, Polynomial.coe_C,
    ←Finset.mul_prod_erase _ (fun j => factor j ^ 3) hi]
  simp only [map_pow,to_series,bar_power]
  have l := congrArg (fun z => z^3) (reciprocal_all i)
  simp only [mul_pow,one_pow] at l
  linear_combination -(∏ j ∈ S.erase i, factor j^3)*pc (f i)*l

lemma drop_nonzero (e : ∑ i∈S, inverse i^3 * pc (f i)=0) {i : ℝ}
    (h : i∈S) (a : i≠0) : f i=0 := by
  have k := congrArg (Polynomial.eval i⁻¹) (cleared e)
  rw [Polynomial.eval_finsetSum,Polynomial.eval_zero,Finset.sum_eq_single_of_mem i h] at k
  · rw [eval_mul,eval_C,eval_prod] at k
    refine (mul_eq_zero.mp k).resolve_right (Finset.prod_ne_zero_iff.mpr ?_)
    intro j e
    rw [eval_pow,bar,eval_sub,eval_one,eval_mul,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun d =>
      (Finset.mem_erase.mp e).1 ((inv_mul_eq_one₀ a).mp d.symm).symm)
  intro j b g
  rw [eval_mul,eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨g.symm,h⟩),mul_zero]
  simp [bar,a]

lemma isolated (e : ∑ i∈S, inverse i^3 * pc (f i)=0) {i : ℝ}
    (h : i∈S) : f i=0 := by
  by_cases a : i=0
  · subst i
    rw [Finset.sum_eq_single_of_mem 0 h] at e
    · have d : inverse 0=1 := by simpa [factor] using reciprocal_all 0
      simpa [d] using congrArg PowerSeries.constantCoeff e
    intro j l w
    rw [drop_nonzero e l w,map_zero,mul_zero]
  exact drop_nonzero e h a

end Beam
