module

public import EqualStep.Rays

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four
variable {ι : Type} {m : ι→ℝ} {o i j : ι} {k : Idx} {x y z : V ℝ}
  {q v : ℝ→Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

lemma Series.add (a : Series f s) (b : Series g p) :
    Series (fun t => f t+g t) (s+p) := fun n => (a n).add (b n)
lemma Series.sub (a : Series f s) (b : Series g p) :
    Series (fun t => f t-g t) (s-p) := fun n => (a n).sub (b n)
lemma Series.mul (a : Series f s) (b : Series g p) :
    Series (fun t => f t*g t) (s*p) := fun n => (a n).mul (b n)
lemma Series.pow (a : Series f s) (k : ℕ) :
    Series (fun t => f t^k) (s^k) := by
  induction k with
  | zero => simpa using const 1
  | succ i ih => simpa only [pow_succ] using ih.mul a

lemma sum_series (A : Finset ι) {F : ι → ℝ → ℝ} {U : ι → ps}
    (z : ∀ i∈A, Series (F i) (U i)) :
    Series (fun t => ∑ i∈A, F i t) (∑ i∈A, U i) := by
  induction A using Finset.induction with
  | empty => simpa using const 0
  | @insert i A d h =>
    simp only [Finset.sum_insert d]
    exact (z i (by simp)).add (h fun j hj => z j (Finset.mem_insert_of_mem hj))

lemma scale_series (ν : ℝ) : Series (scale ν) (1+pc ν*px) := by
  intro n
  have a := (const 1 n).add (((const ν n).shift).down (Nat.le_succ n))
  rw [map_one] at a
  exact a

def project (y : Row ι ps) (x : V ℝ) (i : ι) : ps := ∑ k, y i k * pc (x k)

def Records (q : ℝ → Row ι ℝ) (A : Row ι ps) : Prop :=
  ∀ i k, Series (fun t => q t i k) (A i k)

variable {A : Row ι ps}
lemma Records.dot (h : Records q A) (x : V ℝ) (i : ι) :
    Series (fun t => q t i ⬝ᵥ x) (project A x i) :=
  sum_series _ (F:=fun k t => q t i k * x k) (U:=fun k => A i k * pc (x k))
    (fun k _ => (h i k).mul (const _))

lemma Records.side (h : Records q A) (x : V ℝ) (i j : ι) :
    Series (fun t => (q t j-q t i) ⬝ᵥ x) (project A x j-project A x i) := by
  simp only [sub_dotProduct]
  exact (h.dot x j).sub (h.dot x i)

variable [Fintype ι] (hc : Central m I q v u b ν)
include hc

lemma Central.collect (o : ι) (c : ℝ) : ∃ A, Records (reading ν c q o) A := by
  have e i j := assemble (fun n => hc.all o c n i j)
  choose A z using e
  exact ⟨A,z⟩

end EqualStep
