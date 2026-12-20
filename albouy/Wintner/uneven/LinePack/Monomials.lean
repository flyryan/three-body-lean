module

public import LineSeries.Engine
public import EqualStep.Atoms

@[expose] public section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [CommRing K]

def tag : List ℕ → List K → ℕ → K
  | _, [], _ => 1
  | [], x::_, n => x^n
  | r::R, x::X, n => x^(n%r)*tag R X (n/r)

variable {R D E : List ℕ} {n m : ℕ} {X : List K}

lemma tag_zero (R : List ℕ) (X : List K) : tag R X 0=1 := by
  induction R generalizing X with
  | nil => cases X <;> simp [tag]
  | cons r R ih => cases X <;> simp [tag,ih]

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

end LinePack
