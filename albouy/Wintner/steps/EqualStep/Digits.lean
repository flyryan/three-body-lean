module

public import EqualStep.Series

@[expose] public section
namespace EqualStep.Pack
open Finset

/-! Mixed-radix addresses. The last variable is unbounded. -/

def fits : List ℕ → List ℕ → ℕ → Prop
  | [], _, _ => True
  | _::_, [], _ => False
  | r::R, d::D, n => n%r≤d ∧ fits R D (n/r)

def digits : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r::R, n => n%r :: digits R (n/r)

def room : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | r::R, d::D => decide (d<r) && room R D

noncomputable def tag : List ℕ → List ℝ → ℕ → ℝ
  | _, [], _ => 1
  | [], x::_, n => x^n
  | r::R, x::X, n => x^(n%r)*tag R X (n/r)

abbrev upper := List.zipWith (max : ℕ→ℕ→ℕ)
abbrev joint := List.zipWith (Nat.add : ℕ→ℕ→ℕ)

variable {R D E : List ℕ} {n m : ℕ} {X : List ℝ}

lemma tag_zero (R : List ℕ) (X : List ℝ) : tag R X 0=1 := by
  induction R generalizing X with
  | nil => cases X <;> simp [tag]
  | cons r R ih => cases X <;> simp [tag,ih]

lemma fits_digits (R : List ℕ) (n : ℕ) : fits R (digits R n) n := by
  induction R generalizing n with
  | nil => trivial
  | cons r R ih => exact ⟨le_rfl,ih _⟩

lemma promote (a : fits R D n) (b : fits R E m) :
    fits R (upper D E) n ∧ fits R (upper D E) m := by
  induction R generalizing D E n m with
  | nil => exact ⟨trivial,trivial⟩
  | cons r R ih =>
    cases D with
    | nil => exact False.elim a
    | cons d D =>
      cases E with
      | nil => exact False.elim b
      | cons e E =>
        obtain ⟨ad,ar⟩:=a
        obtain ⟨be,br⟩:=b
        obtain ⟨i,j⟩:=ih ar br
        exact ⟨⟨le_max_of_le_left ad,i⟩,⟨le_max_of_le_right be,j⟩⟩

lemma address (a : fits R D n) (b : fits R E m) (h : room R (joint D E)=true) :
    fits R (joint D E) (n+m) ∧ tag R X (n+m)=tag R X n*tag R X m := by
  induction R generalizing D E n m X with
  | nil =>
    refine ⟨trivial,?_⟩
    cases X <;> simp [tag,pow_add]
  | cons r R ih =>
    cases D with
    | nil => exact False.elim a
    | cons d D =>
      cases E with
      | nil => exact False.elim b
      | cons e E =>
        obtain ⟨ad,ar⟩:=a
        obtain ⟨be,br⟩:=b
        have dj:=Nat.add_le_add ad be
        simp only [joint,List.zipWith_cons_cons,room,Bool.and_eq_true,decide_eq_true_eq] at h
        have p : n%r+m%r<r := lt_of_le_of_lt dj h.1
        have md : (n+m)%r=n%r+m%r := by rw [Nat.add_mod,Nat.mod_eq_of_lt p]
        have dv:=Nat.add_div_eq_of_add_mod_lt p
        refine ⟨⟨md ▸ dj,?_⟩,?_⟩
        · rw [dv]
          exact (ih (X:=X) ar br h.2).1
        cases X with
        | nil => simp [tag]
        | cons x X =>
          simp only [tag,dv,md,pow_add,(ih (X:=X) ar br h.2).2]
          ring

end EqualStep.Pack
