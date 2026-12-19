module

public import Reef.Cut

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

inductive Pair (R : Graph) (t : ps) (z : TT) : ℕ → Graph
| empty : Pair R t z 0 0 0
| push {a f : ps} {v g : TT} {n : ℕ} (l : R a v) (r : Pair R t z n f g) :
    Pair R t z (n+1) (a*t^n+f) (v*z^n+g)

def Extend (R : Graph) (t : ps) (z : TT) : Graph :=
  fun f g => ∃ n, Pair R t z n f g

variable {b : ℂ} {R : Graph} {t f h a g : ps} {z v y w : TT} {n : ℕ}

namespace Pair
lemma nil (u : Tape b R) (t : ps) (z : TT) (n : ℕ) : Pair R t z n 0 0 := by
  induction n with
  | zero => exact empty
  | succ n ih => simpa only [zero_mul,zero_add] using push u.zero ih

lemma initial (t : ps) (z : TT) (h : R f v) : Pair R t z 1 f v := by
  simpa only [pow_zero,mul_one,add_zero] using push h (.empty : Pair R t z 0 0 0)

lemma budget (p : Pair R t z n f v) : Below R t n f := by
  induction p with
  | empty => exact .empty
  | push l _ ih => exact .push ⟨_,l⟩ ih

lemma sound (u : Tape b R) (d : New R t) (p : Pair R t z n f v) (h : f=0) :
    Same v 0 := by
  induction p with
  | empty => exact .refl _
  | @push a f v g n l r ih =>
    have e : a=0 := by
      by_contra y
      exact d.independent u ⟨_,l⟩ y r.budget h
    rw [e,zero_mul,zero_add] at h
    rw [e] at l
    simpa only [zero_mul,zero_add] using ((u.sound l).mul (Same.refl (z^n))).add (ih h)

lemma widen (u : Tape b R) (p : Pair R t z n f v) : Pair R t z (n+1) f v := by
  simpa only [zero_mul,zero_add] using push u.zero p

lemma grow (u : Tape b R) (p : Pair R t z n f v) {m : ℕ} (h : n≤m) :
    Pair R t z m f v := by
  induction h with
  | refl => exact p
  | step _ j => exact j.widen u

lemma add (u : Tape b R) (p : Pair R t z n f v) (q : Pair R t z n g w) :
    Pair R t z n (f+g) (v+w) := by
  induction p generalizing g w with
  | empty => rwa [zero_add,zero_add]
  | push l _ ih =>
    cases q with
    | push j s =>
      rw [add_add_add_comm,←add_mul,add_add_add_comm (_*_ : TT),←add_mul]
      exact push (u.add l j) (ih s)

lemma neg (u : Tape b R) (p : Pair R t z n f v) : Pair R t z n (-f) (-v) := by
  induction p with
  | empty => rw [neg_zero,neg_zero];exact .empty
  | push h _ ih => rw [neg_add,←neg_mul,neg_add,←neg_mul]; exact .push (u.neg h) ih

lemma scale (u : Tape b R) (p : Pair R t z n f v) (l : R a y) :
    Pair R t z n (a*f) (y*v) := by
  induction p with
  | empty => rw [mul_zero,mul_zero];exact .empty
  | push h _ ih =>
    rw [mul_add,←mul_assoc,mul_add,←mul_assoc]
    exact .push (u.mul l h) ih

lemma shift (u : Tape b R) (p : Pair R t z n f v) : Pair R t z (n+1) (t*f) (z*v) := by
  induction p with
  | empty => rw [mul_zero,mul_zero];exact nil u _ _ _
  | push h _ ih =>
    rw [mul_add,mul_left_comm,←pow_succ',mul_add,mul_left_comm z,←pow_succ']
    exact .push h ih

end Pair

end Reef
