module

public import ThreeBody.SpaceTaylorUnique
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Lagrange

/-! # Polynomial jets representing analytic functions to a fixed order -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Polynomial

variable {m n : ℕ} {f g : ℂ → ℂ} {p q : ℂ[X]}

structure Fits (n : ℕ) (f : ℂ → ℂ) (p : ℂ[X]) : Prop where
  hol : AnalyticAt ℂ f 0
  matchCoeff : ∀ m ≤ n, discCoeff f m = p.coeff m

lemma discCoeff_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    discCoeff (fun z => f z * g z) n =
      ∑ i ∈ Finset.range (n+1), discCoeff f i * discCoeff g (n-i) := by
  simp only [discCoeff,smul_eq_mul,
    iteratedDeriv_fun_mul (n := n) hf.contDiffAt hg.contDiffAt,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range_succ_iff.mp hi
  have he : (n.choose i : ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h₁ : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h₂ : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h₃ : ((n-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-i)
  field_simp
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 * he

lemma Fits.constant (n : ℕ) (c : ℂ) : Fits n (fun _ => c) (C c) := by
  refine ⟨analyticAt_const, ?_⟩
  intro m _
  cases m with
  | zero => simp [discCoeff_zero]
  | succ k => simp [discCoeff,iteratedDeriv_const]

lemma Fits.add (hf : Fits n f p) (hg : Fits n g q) :
    Fits n (fun z => f z + g z) (p+q) := by
  refine ⟨hf.hol.fun_add hg.hol, ?_⟩
  intro m hm
  rw [coeff_add,← hf.matchCoeff m hm,← hg.matchCoeff m hm]
  simp only [discCoeff,iteratedDeriv_fun_add (n := m)
    hf.hol.contDiffAt hg.hol.contDiffAt,smul_add]

lemma Fits.sub (hf : Fits n f p) (hg : Fits n g q) :
    Fits n (fun z => f z - g z) (p-q) := by
  refine ⟨hf.hol.fun_sub hg.hol, ?_⟩
  intro m hm
  rw [coeff_sub,← hf.matchCoeff m hm,← hg.matchCoeff m hm]
  simp only [discCoeff,iteratedDeriv_fun_sub (n := m)
    hf.hol.contDiffAt hg.hol.contDiffAt,smul_sub]

lemma Fits.mul (hf : Fits n f p) (hg : Fits n g q) :
    Fits n (fun z => f z * g z) (p*q) := by
  refine ⟨hf.hol.fun_mul hg.hol, ?_⟩
  intro m hm
  rw [discCoeff_mul hf.hol hg.hol,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hf.matchCoeff i ((Finset.mem_range_succ_iff.mp hi).trans hm),
    hg.matchCoeff _ ((Nat.sub_le _ _).trans hm)]

end ThreeBody.Space
