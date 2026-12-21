module

public import LineJet.Equations

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

open Expr Finset
variable {E : Env} {p : Plan} {q : Tape} {s : Data} {x : Positions}
  {n k : ℕ} {c i : Slot} {q₀ : Blocks} {J : ℕ→Expr}

lemma eval_sum (E : Env) (f : ℕ→Expr) (n : ℕ) :
    val E (combine f n)=∑ i ∈ range n,val E (f i) := by
  induction n with
  | zero => rw [combine,eval_nat,Nat.cast_zero,range_zero,sum_empty]
  | succ n ih => rw [combine,eval_add,ih,sum_range_succ]

lemma edge_two (E : Env) (r d : ℝ) : val (edge E r d) (atom 2)=r := by
  rw [eval_atom,read_prime _ Nat.prime_two];simp [edge]

lemma edge_three (E : Env) (r d : ℝ) : val (edge E r d) (atom 3)=d := by
  rw [eval_atom,read_prime _ Nat.prime_three];simp [edge]

lemma eval_line {A : Row Expr} {v : Row ℝ}
    (h : ∀ i,Pure E (A i) (v i)) (r d : ℝ) :
    val (edge E r d) (line A)=lin v r d := by
  simp only [line,lin,eval_add,eval_mul,edge_two,edge_three,fun i=>h i r d]

lemma eval_weight (E : Env) (n k : ℕ) :
    val E (weight n k)=Strait.weight n k := by
  simp [weight,Strait.weight,eval_rat]

lemma eval_drift (E : Env) (h : 0<n) : val E (drift n)=shift n := by
  rw [drift,shift,eval_rat]
  push_cast [Nat.cast_sub (show 1≤n from h)]
  ring

lemma eval_gain (E : Env) (n : ℕ) :
    val E (gain n)=((n:ℝ)*((n:ℝ)+1))⁻¹ := by
  simp [gain,eval_rat]

lemma first_match (h : Seeds E p s) (w : Law s x) :
    Accurate E (start p) s x 0 := by
  constructor
  · intro c n hn i r d
    rcases show n=0 ∨ n=1 by omega with rfl|rfl
    · rw [w.start]
      cases c <;> cases i <;> simp [start,beginAt,basis,triple,eval_nat]
    rw [w.speed]
    cases c <;> cases i <;>
      simp [start,velocity,next,triple,eval_nat,h.slope r d,h.pitch r d]
  intro k hk r d
  rw [Nat.eq_zero_of_le_zero hk,factorAt]
  change val _ (1:Expr)=1
  simp [eval_nat]

lemma eval_square (g : Encodes E q₀ x n) (a : k≤n) (c : Slot) (r d : ℝ) :
    val (edge E r d) (square (q₀ c) k)=normTerm (x c) r d k := by
  rw [square,eval_sum,normTerm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have v : j≤k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [eval_mul,eval_line (g c _ (v.trans a)),eval_line (g c _ ((Nat.sub_le _ _).trans a))]

lemma eval_radius (h : Seeds E p s) (g : Encodes E q₀ x n) (a : k≤n) (r d : ℝ) :
    val (edge E r d) (radius p q₀ k)=normSq s x r d k := by
  simp only [radius,normSq,eval_add,eval_mul,h.wide r d,h.high r d,eval_square g a]

end LineJet
