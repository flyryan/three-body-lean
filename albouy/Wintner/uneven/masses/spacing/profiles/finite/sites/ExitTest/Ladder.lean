module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace ExitTest

variable {A : Type} [CommRing A] [Algebra ℚ A] {D : Derivation ℚ A A} {s x y : A}

/-- The time operator is t d/dt. Subtracting a nonnegative integer
leaves an operator with a controlled inverse at positive infinity. -/
def step (D : Derivation ℚ A A) (i : ℕ) (x : A) := D x - i * x

lemma step_add (D : Derivation ℚ A A) (i : ℕ) (x y : A) :
    step D i (x+y) = step D i x + step D i y := by
  simp only [step,map_add,mul_add]
  abel

lemma step_mul (D : Derivation ℚ A A) (i j : ℕ) (x y : A) :
    step D (i+j) (x*y) = step D i x * y + x * step D j y := by
  simp only [step,D.leibniz,smul_eq_mul,Nat.cast_add]
  ring

lemma step_comm (D : Derivation ℚ A A) (i j : ℕ) (x : A) :
    step D i (step D j x)=step D j (step D i x) := by
  simp only [step,map_sub,D.leibniz,smul_eq_mul,D.map_natCast]
  ring

/-- A finite chain of shifted time derivatives takes x to s times y. -/
inductive Link (D : Derivation ℚ A A) (s : A) : A → A → Prop
  | stop {x y : A} (e : x=s*y) : Link D s x y
  | next {x y : A} (i : ℕ) (a : Link D s (step D i x) y) : Link D s x y

def Ready (D : Derivation ℚ A A) (s x : A) : Prop := ∃ y, Link D s x y

lemma take (i : ℕ) (h : Ready D s (step D i x)) : Ready D s x :=
  h.elim fun _ e => ⟨_, .next i e⟩

lemma ready_dvd (e : s ∣ x) : Ready D s x :=
  e.elim fun _ a => ⟨_, .stop a⟩

lemma ready_zero (e : D x=0) : Ready D s x := by
  apply take 0
  apply ready_dvd
  simp [step,e]

lemma dvd_step (a : D s = -s) (h : s ∣ x) (i : ℕ) : s ∣ step D i x := by
  obtain ⟨u,rfl⟩:=h
  refine ⟨D u-u-i*u,?_⟩
  simp only [step,D.leibniz,smul_eq_mul,a]
  ring

lemma Ready.shift (h : Ready D s x) (a : D s = -s) (j : ℕ) : Ready D s (step D j x) := by
  obtain ⟨_,e⟩:=h
  induction e with
  | stop e => exact ready_dvd (dvd_step a ⟨_,e⟩ j)
  | next i _ ih =>
    apply take i
    rwa [step_comm]

lemma Ready.plus_dvd (h : Ready D s x) (a : D s = -s) (k : s ∣ y) : Ready D s (x+y) := by
  obtain ⟨_,e⟩:=h
  induction e generalizing y with
  | stop e => exact ready_dvd (dvd_add ⟨_,e⟩ k)
  | next i _ ih =>
    apply take i
    rw [step_add]
    exact ih (dvd_step a k i)

lemma Ready.plus (h : Ready D s x) (a : D s = -s) (k : Ready D s y) : Ready D s (x+y) := by
  obtain ⟨_,e⟩:=h
  induction e generalizing y with
  | stop e => rw [add_comm];exact k.plus_dvd a ⟨_,e⟩
  | next i _ ih =>
    apply take i
    rw [step_add]
    exact ih (k.shift a i)

lemma Ready.times (h : Ready D s x) (a : D s = -s) (k : Ready D s y) : Ready D s (x*y) := by
  obtain ⟨_,e⟩:=h
  induction e generalizing y with
  | stop e => exact ready_dvd (dvd_mul_of_dvd_left ⟨_,e⟩ _)
  | @next x _ i _ ih =>
    obtain ⟨_,f⟩:=k
    induction f with
    | stop e => exact ready_dvd (dvd_mul_of_dvd_right ⟨_,e⟩ _)
    | next j g hj =>
      apply take (i+j)
      rw [step_mul]
      exact (ih ⟨_, .next j g⟩).plus a hj

end ExitTest
