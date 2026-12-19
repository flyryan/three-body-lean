module

public import Foam.Tiers

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
variable {p q : Deck} {f g : ℝ → ℝ} {s t u v : ps} {n : ℕ}

private def nextTerm (p : ℝ[X]) (i : ℕ) : ℝ := if i=0 then 0 else p.coeff (i-1)

private lemma next_product (a b : ℝ[X]) (i j k : ℕ) (r : i+j=k+1)
    (l : a.natDegree ≤ i) (m : b.natDegree ≤ j) :
    (a*b).coeff k = a.coeff i * nextTerm b j + nextTerm a i * b.coeff j := by
  rw [coeff_mul]
  trans ∑ z ∈ Finset.antidiagonal k,
    ((if (i,j-1)=z then a.coeff i * nextTerm b j else 0) +
     (if (i-1,j)=z then nextTerm a i * b.coeff j else 0))
  · refine Finset.sum_congr rfl ?_
    rintro ⟨s,t⟩ h
    have w : s+t=k := Finset.mem_antidiagonal.mp h
    simp only [Prod.mk.injEq]
    by_cases h₁ : i<s
    · rw [coeff_eq_zero_of_natDegree_lt (l.trans_lt h₁),zero_mul,
        ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
    by_cases h₂ : j<t
    · rw [coeff_eq_zero_of_natDegree_lt (m.trans_lt h₂),mul_zero,
        ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
    by_cases h₃ : s=i
    · rw [ite_eq_left (by omega),ite_eq_right (by omega),add_zero,nextTerm,ite_eq_right (by omega),
        h₃,show t=j-1 by omega]
    rw [ite_eq_right (by omega),ite_eq_left (by omega),zero_add,nextTerm,ite_eq_right (by omega),
      show s=i-1 by omega,show t=j by omega]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq]
  simp only [Finset.mem_antidiagonal]
  congr 1
  · by_cases z : j=0
    · simp [nextTerm,z]
    rw [ite_eq_left (by omega)]
  · by_cases z : i=0
    · simp [nextTerm,z]
    rw [ite_eq_left (by omega)]

private lemma read_next (w : ∀ i≤n, (p (i+1)).coeff i = PowerSeries.coeff i t)
    {i : ℕ} (l : i ≤ n+1) :
    nextTerm (p i) i = PowerSeries.coeff i (px*t) := by
  cases i with
  | zero => simp [nextTerm]
  | succ m => simpa [nextTerm,PowerSeries.coeff_succ_X_mul] using w m (by omega)

lemma Layer.mul (a : Layer f s t) (b : Layer g u v) :
    Layer (fun x => f x * g x) (s*u) (s*v+t*u) := by
  intro n
  obtain ⟨p,h,r,w⟩ := a n
  obtain ⟨q,k,d,z⟩ := b n
  refine ⟨_,h.mul k,fun i e => ?_,fun i e => ?_⟩
  · rw [convolution,finsetSum_coeff,PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have x := Finset.mem_antidiagonal.mp ha
    have v' : a.1 ≤ n+1 := by omega
    have w' : a.2 ≤ n+1 := by omega
    rw [← x,coeff_mul_add_eq_of_natDegree_le (h.degree _ v') (k.degree _ w'),r _ v',d _ w']
  rw [← PowerSeries.coeff_succ_X_mul,show px*(s*v+t*u)=s*(px*v)+(px*t)*u by ring,
    map_add,PowerSeries.coeff_mul,PowerSeries.coeff_mul,← Finset.sum_add_distrib,
    convolution,finsetSum_coeff]
  refine Finset.sum_congr rfl fun a ha => ?_
  have c := Finset.mem_antidiagonal.mp ha
  have v' : a.1 ≤ n+1 := by omega
  have w' : a.2 ≤ n+1 := by omega
  rw [next_product _ _ _ _ _ c (h.degree _ v') (k.degree _ w'),r _ v',d _ w',
    read_next w v',read_next z w']

end Foam
