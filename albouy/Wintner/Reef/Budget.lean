module

public import Reef.Tape

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

/-- A polynomial in one actual primitive, of degree strictly below n. -/
inductive Below (R : Graph) (t : ps) : ℕ → ps → Prop
| empty : Below R t 0 0
| push {a f : ps} {n : ℕ} (l : Dom R a) (r : Below R t n f) :
    Below R t (n+1) (a*t^n+f)

variable {b : ℂ} {R : Graph} {t f g a : ps} {n : ℕ}

namespace Below
lemma nil (u : Tape b R) (t : ps) (n : ℕ) : Below R t n 0 := by
  induction n with
  | zero => exact empty
  | succ n ih => simpa only [zero_mul,zero_add] using push u.nil ih

lemma top (u : Tape b R) (t : ps) (n : ℕ) (l : Dom R a) :
    Below R t (n+1) (a*t^n) := by
  simpa only [add_zero] using push l (nil u t n)

lemma prev (p : Below R t (n+1) g) :
    ∃ a f, Dom R a ∧ Below R t n f ∧ g=a*t^n+f := by
  cases p with | push i j => exact ⟨_,_,i,j,rfl⟩

lemma small (p : Below R t 0 f) : f=0 := by cases p; rfl

lemma here (p : Below R t 1 f) : Dom R f := by
  obtain ⟨a,g,h,j,rfl⟩ := p.prev
  rwa [j.small,pow_zero,add_zero,mul_one]

lemma widen (u : Tape b R) (p : Below R t n g) : Below R t (n+1) g := by
  simpa only [zero_mul,zero_add] using push u.nil p

lemma grow (u : Tape b R) (p : Below R t n g) {k : ℕ} (j : n ≤ k) : Below R t k g := by
  induction j with
  | refl => exact p
  | step _ h => exact h.widen u

lemma add (u : Tape b R) (p : Below R t n f) (q : Below R t n g) :
    Below R t n (f+g) := by
  induction p generalizing g with
  | empty => rwa [zero_add]
  | @push x y n i _ ih =>
    obtain ⟨a,z,h,j,rfl⟩ := q.prev
    rw [add_add_add_comm,←add_mul]
    exact push (u.plus i h) (ih j)

lemma neg (u : Tape b R) (p : Below R t n f) : Below R t n (-f) := by
  induction p with
  | empty => rw [neg_zero];exact empty
  | push h _ ih => rw [neg_add,←neg_mul];exact push (u.opp h) ih

lemma sub (u : Tape b R) (p : Below R t n f) (q : Below R t n g) :
    Below R t n (f-g) := by
  rw [sub_eq_add_neg]
  exact p.add u (q.neg u)

lemma scale (u : Tape b R) (p : Below R t n f) (j : Dom R a) :
    Below R t n (a*f) := by
  induction p with
  | empty => rw [mul_zero]; exact empty
  | push h _ ih => rw [mul_add,←mul_assoc]; exact push (u.times j h) ih

lemma shift (u : Tape b R) (p : Below R t n f) :
    Below R t (n+1) (t*f) := by
  induction p with
  | empty => rw [mul_zero]; exact nil u _ _
  | push h _ ih => rw [mul_add,mul_left_comm,←pow_succ']; exact push h ih

lemma plug (u : Tape b R) (t : ps) (l : Dom R a) : Below R t 1 a := by
  simpa only [pow_zero,mul_one] using top u t 0 l

lemma nat (u : Tape b R) (n : ℕ) : Dom R (n:ps) := by simpa using u.scalar n

lemma step (u : Tape b R) (e : Dom R (δ t)) (h : Dom R a) (n : ℕ) :
    Below R t n (δ (a*t^n) - δ a*t^n) := by
  cases n with
  | zero => rw [pow_zero,mul_one,mul_one,sub_self];exact empty
  | succ n =>
    have a' := top u t n (u.times (u.times h (nat u (n+1))) e)
    convert a' using 1
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow]
    simp only [Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul]
    ring

lemma diff (u : Tape b R) (p : Below R t n f) (e : Dom R (δ t)) : Below R t n (δ f) := by
  induction p with
  | empty => rw [map_zero]; exact empty
  | @push a f n h p ih =>
    have r := (step u e h n).add u ih
    rw [map_add,show δ (a*t^n)+δ f=δ a*t^n+(δ (a*t^n)-δ a*t^n+δ f) by ring]
    exact push (u.prime h) r
end Below

end Reef
