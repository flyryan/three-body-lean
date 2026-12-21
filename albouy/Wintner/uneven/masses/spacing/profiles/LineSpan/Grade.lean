module

public import LineSpan.Bound

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr


/-- The clock multiplier, pitch and last metric weight use the prime
keys 5, 7 and 11. The two edge variables are set to zero after reading. -/
def change (E : Env) (p w : ℝ→ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  if k=5 then x else if k=7 then p x else if k=11 then w x else E k

structure Track (E : Env) (F : ℝ→Env) (P W : Expr) : Prop where
  a : ∀ x,F x 5=x
  pitch : AtMost 1 (fun x=>F x 7) (val E P)
  height : AtMost 2 (fun x=>F x 11) (val E W)
  same : ∀ x k,k≠5 → k≠7 → k≠11 → F x k=E k

lemma read_off {E : Env} {F : ℝ→Env} {P W : Expr} (h : Track E F P W)
    (x : ℝ) (n : ℕ) (a : ¬5∣n) (b : ¬7∣n) (c : ¬11∣n) :
    read (F x) n=read E n := by
  have d : n≠0:=by intro e;apply a;rw [e];simp
  unfold LineJet.read
  rw [ite_eq_right d,ite_eq_right d]
  apply Finsupp.prod_congr
  intro k hk
  have m:=Finsupp.mem_support_iff.mp hk
  have h₁ : k≠5:=by rintro rfl;exact m (Nat.factorization_eq_zero_of_not_dvd a)
  have h₂ : k≠7:=by rintro rfl;exact m (Nat.factorization_eq_zero_of_not_dvd b)
  have h₃ : k≠11:=by rintro rfl;exact m (Nat.factorization_eq_zero_of_not_dvd c)
  rw [h.same _ _ h₁ h₂ h₃]

abbrev Test := Bool × Expr

def boost (p : Expr) (f : Test) : Test := (f.1,p*f.2)
def off (d k : ℕ) : Test := (true,if d=0 then atom k else 0)

def top (P W : Expr) : ℕ→ℕ→ℕ→Test
  | 0,_,_ => (false,0)
  | n+1,d,k =>
    if 5∣k then
      if d=0 then (false,0) else top P W n (d-1) (k/5)
    else if 7∣k then
      if d=0 then (false,0) else boost P (top P W n (d-1) (k/7))
    else if 11∣k then
      if d<2 then (false,0) else boost W (top P W n (d-2) (k/11))
    else off d k

lemma key_value (E : Env) {k p : ℕ} (h : p∣k) (a : Nat.Prime p) :
    read E k=E p*read E (k/p) :=
  (congrArg (read E) (Nat.mul_div_cancel' h)).symm.trans
    ((read_mul _ _ _).trans (by rw [read_prime E a]))

end LineSpan
