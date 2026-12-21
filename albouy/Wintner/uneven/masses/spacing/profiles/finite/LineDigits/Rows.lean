module

public import LineDigits.Flow
public import LineLanes.Point

@[expose] public section
namespace LineDigits
open Polynomial

open LineLanes
noncomputable section
namespace Pack

def power (a : Pack) : ℕ → Pack
  | 0=>lit 1
  | n+1=>power a n*a

def sign (i : ℤ) : Pack :=
  if i<0 then -(lit i.natAbs) else lit i.natAbs

def select (j : ℕ) : Input :=
  target (lit (if j=0 then 1 else 0)) (lit (if j=1 then 1 else 0))
    (lit (if j=2 then 1 else 0))

def piece (j i : ℕ) (a : ℤ) : Pack :=
  if (if part i=0 then 0 else if part i=1 then 1 else 2)=j then
    sign a * power k (ix i) * power n (iy i) * power w (iz i)
  else lit 0

def row (j : ℕ) : Equation → Pack
  | []=>lit 0
  | (i,a)::r=>piece j i a + row j r

def test (d h : ℕ) (r : Equation) (j : ℕ) : Bool :=
  (volume (select j) d + -(lit h*row j r)).check

variable {R : Type} [CommRing R] (x y z : R)
lemma read_pow (a : Pack) (i : ℕ) : read x y z (power a i)=(read x y z a)^i := by
  induction i with
  | zero=>simp [power]
  | succ i ih=>simp [power,ih,pow_succ]

lemma read_sign (a : ℤ) : read x y z (sign a)=a := by
  cases a with
  | ofNat a=>simp [sign,not_lt_of_ge (Int.natCast_nonneg a)]
  | negSucc a=>simp [sign]

def spot (x y z : R) (j i : ℕ) :=
  (if (if part i=0 then 0 else if part i=1 then 1 else 2)=j then (1:R) else 0) *
  (x^ix i * y^iy i * z^iz i)

lemma read_piece (j i : ℕ) (a : ℤ) : read x y z (piece j i a)=a • spot x y z j i := by
  unfold piece spot
  split_ifs <;> simp [read_pow,read_sign,zsmul_eq_mul,mul_assoc]

lemma read_row (j : ℕ) (r : Equation) :
    read x y z (row j r)=value (spot x y z j) 0 r := by
  induction r with
  | nil=>simp [row,value]
  | cons a r ih=>
    obtain ⟨i,t⟩:=a
    rw [row,read_plus,read_piece,ih,value,Nat.add_zero]

theorem row_eq {d h j : ℕ} {r : Equation} (t : test d h r j) :
    read x y z (volume (select j) d) = h * value (spot x y z j) 0 r := by
  have e:=checked x y z t
  rw [read_plus,read_neg,read_mul,read_lit,read_row,←sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

end Pack
end

end LineDigits
