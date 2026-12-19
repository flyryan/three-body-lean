module

public import Tide.Read

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

open Finset
variable {f g : ℝ → ℝ} {A B : bk}
open scoped Classical

namespace Read
lemma mul (h : Read f A) (k : Read g B) : Read (fun t => f t*g t) (A*B) := by
  intro n
  obtain ⟨p,v,d⟩ := h n
  obtain ⟨q,w,e⟩ := k n
  refine ⟨_,v.mul w,fun i j o => ?_⟩
  rw [convolution,finsetSum_coeff,PowerSeries.coeff_mul,map_sum]
  simp only [Polynomial.coeff_mul,PowerSeries.coeff_mul]
  rw [sum_comm,sum_comm (s:=antidiagonal i)]
  apply sum_congr rfl
  intro c l
  have u := mem_antidiagonal.mp l
  symm
  let F (a : ℕ × ℕ) := (p a.1).coeff c.1 * (q a.2).coeff c.2
  have z : (∑ a∈(antidiagonal (i+j)).filter fun a => c.1≤a.1 ∧ c.2≤a.2,F a) =
      ∑ a∈antidiagonal (i+j), F a := by
    rw [sum_filter]
    apply sum_congr rfl
    intro a m
    have b := mem_antidiagonal.mp m
    split
    · rfl
    rename_i t
    unfold F
    by_cases y : c.1≤a.1
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (w.degree a.2 (by omega)) (by omega : a.2<c.2)),mul_zero]
    rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (v.degree a.1 (by omega)) (by omega : a.1<c.1)),zero_mul]
  rw [←z]
  refine sum_bij' (fun a _ => (a.1+c.1,a.2+c.2))
    (fun a _ => (a.1-c.1,a.2-c.2)) ?_ ?_ ?_ ?_ ?_
  · intro a m
    simp only [mem_antidiagonal,mem_filter] at m ⊢
    omega
  · intro a m
    simp only [mem_antidiagonal,mem_filter] at m ⊢
    omega
  · intro a _
    simp
  · rintro ⟨x,y⟩ m
    simp only [mem_filter] at m
    ext <;> simp only <;> omega
  · intro a m
    have z' := mem_antidiagonal.mp m
    unfold F
    dsimp only
    rw [d _ _ (by omega), e _ _ (by omega)]

lemma pow (h : Read f A) (n : ℕ) : Read (fun t => f t^n) (A^n) := by
  induction n with
  | zero => simp only [pow_zero];exact one
  | succ n i => simp only [pow_succ];exact i.mul h

lemma sum {ι : Type*} {F : ι→ℝ→ℝ} {U : ι→bk} (s : Finset ι)
    (h : ∀i∈s,Read (F i) (U i)) : Read (fun t => ∑i∈s,F i t) (∑i∈s,U i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact nil
  | @insert i s k v =>
    simp only [sum_insert k]
    exact (h i (mem_insert_self _ _)).add (v fun i p => h i (mem_insert_of_mem p))

end Read

end Tide
