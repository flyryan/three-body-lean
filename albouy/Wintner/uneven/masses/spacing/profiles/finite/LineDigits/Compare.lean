module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open LineLanes
noncomputable section
open Pack
variable {R : Type} [Field R] [CharZero R] {x y z b a e : R}

def transferRow (x y z b a e : R) (d : ℕ) :=
  b*read x y z (volume (select 0) d) +
  a*read x y z (volume (select 1) d) +
  e*read x y z (volume (select 2) d)

omit [CharZero R] in
lemma mixSpot (x y z b a e : R) (i : ℕ) :
    obs x y z b a e i =
      b*spot x y z 0 i+a*spot x y z 1 i+e*spot x y z 2 i := by
  unfold obs LineLanes.monomial spot
  by_cases j : part i=0
  · simp [j]
  by_cases l : part i=1 <;>simp [j,l]

omit [CharZero R] in
lemma mixRow (x y z b a e : R) (q : Equation) :
    value (obs x y z b a e) 0 q =
    b*value (spot x y z 0) 0 q+a*value (spot x y z 1) 0 q+e*value (spot x y z 2) 0 q := by
  induction q with
  | nil=>simp [value]
  | cons s q ih=>
    obtain ⟨i,t⟩:=s
    simp only [value,ih,mixSpot,zsmul_eq_mul]
    ring1

theorem row_zero {d h : ℕ} {q : Equation} (u : transferRow x y z b a e d=0)
    (v₀ : test d h q 0) (v₁ : test d h q 1) (v₂ : test d h q 2) (pos : h≠0) :
    value (obs x y z b a e) 0 q=0 := by
  have ne : (h:R)≠0:=Nat.cast_ne_zero.mpr pos
  apply (mul_eq_zero.mp (show (h:R)*value (obs x y z b a e) 0 q=0 from ?_)).resolve_left ne
  rw [mixRow]
  unfold transferRow at u
  rw [row_eq x y z v₀,row_eq x y z v₁,row_eq x y z v₂] at u
  rw [←u]
  ring1

def passes (x y z b a e : R) :=
  ∀ d : ℕ,9≤d → d≤23 → transferRow x y z b a e d=0

end

end LineDigits
