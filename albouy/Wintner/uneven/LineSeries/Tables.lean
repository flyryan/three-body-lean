module

public import LineSeries.Expansion
public import LineSeries.Contact

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open IsLocalRing

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {b c t p : ℝ} {r s u v : F}

section Tables
variable [Field R]

/-- A finite coefficient table padded on the unused entries. -/
def rate (R : Type) [Field R] (n : ℕ) : R :=
  if 0<n ∧ n≤8 then (((n:R)+1)*n)⁻¹ else 0

def shift (l : R) (n : ℕ) : R := l*(1-((n:R)-1)*n/2)

def influence (R : Type) [Field R] (n k : ℕ) : R :=
  if n<8 then -(3*((k:R)+1)+2*((n-k:ℕ):R))/(2*(n+1:R)) else 0

def template (μ X : Vec R) (K : Pairs R) (l b t p : R) : Seed R where
  X:=X
  U:=b • ![0,0,1,t]
  V:=p • X+![0,0,1,t]
  μ:=μ
  cube:=K
  sq i j:=((diff X i j)^2)⁻¹
  a:=0
  w:=0
  gain:=rate R
  drift:=shift l
  slope:=influence R

end Tables

def demo (b t p : F) := template weights grid inverses 8 b t p

lemma inverse {c : ℝ} {s : F} (h : Red A c s) (e : s≠0) : Red A c⁻¹ s⁻¹ := by
  simpa only [one_div] using Red.one.div h e

lemma small {n : ℕ} (p : 0<n) (q : n≤9) : (n:F)≠0 := by
  interval_cases n <;> decide

lemma small_succ {n : ℕ} (q : n≤8) : (n:F)+1≠0 := by
  simpa only [Nat.cast_add,Nat.cast_one] using small (n:=n+1) (by omega) (by omega)

lemma rate_match (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (n : ℕ) :
    Red A (rate ℝ n) (rate F n) := by
  unfold rate
  split
  next h =>
    exact inverse (((Red.nat n).add Red.one).mul (Red.nat n))
      (mul_ne_zero (small_succ (by omega)) (small h.1 (by omega)))
  · exact .zero

lemma shift_match (e : Red A b r) (n : ℕ) : Red A (shift b n) (shift r n) :=
  e.mul (Red.one.sub ((((Red.nat n).sub Red.one).mul (Red.nat n)).div (Red.nat 2) (by decide)))

lemma influence_match (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (n k : ℕ) :
    Red A (influence ℝ n k) (influence F n k) := by
  unfold influence
  split
  next hn =>
    exact (((Red.nat 3).mul ((Red.nat k).add Red.one)).add
      ((Red.nat 2).mul (Red.nat (n-k)))).neg.div
      ((Red.nat 2).mul ((Red.nat n).add Red.one))
      (mul_ne_zero (by decide) (small_succ (by omega)))
  · exact .zero

end LineSeries
