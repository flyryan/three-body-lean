module

public import ThreeBody.SpaceSturmQuery

/-! # A dense rational arithmetic backend. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

/-- Rational polynomials as dense lists, lowest coefficient first.
Trailing zeroes are allowed. -/
abbrev Row := List ℚ

namespace Row

noncomputable def realize : Row → ℝ[X]
  | [] => 0
  | a::p => X*realize p+C (a:ℝ)

def trim : Row → Row
  | [] => []
  | a::p =>
    match trim p with
    | [] => if a=0 then [] else [a]
    | b::s => a::b::s

def tip : Row → ℚ
  | [] => 0
  | [a] => a
  | _::b::p => tip (b::p)

def plus : Row → Row → Row
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::plus p q

def times (u : ℚ) (p : Row) : Row := p.map (u*·)
def minus (p q : Row) := plus p (times (-1) q)

def shift : ℕ → Row → Row
  | 0,p => p
  | k+1,p => 0::shift k p

def product : Row → Row → Row
  | [],_ => []
  | a::p,q => plus (times a q) (0::product p q)

def differential : Row → Row
  | [] => []
  | _::p => plus p (0::differential p)

theorem trim_ok (p : Row) : realize (trim p)=realize p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [trim,realize,←ih]
    cases trim p with
    | nil =>
      by_cases h : a=0 <;> simp [realize,h]
    | cons => rfl

theorem plus_ok (p q : Row) : realize (plus p q)=realize p+realize q := by
  induction p generalizing q with
  | nil => simp [plus,realize]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,realize]
    | cons b q =>
      rw [plus,realize,realize,realize,ih,Rat.cast_add,map_add]
      ring

theorem times_ok (a : ℚ) (p : Row) : realize (times a p)=C (a:ℝ)*realize p := by
  induction p with
  | nil => simp [realize,times]
  | cons b p ih =>
    change realize (a*b::times a p)=_
    rw [realize,realize,ih,Rat.cast_mul,map_mul]
    ring

theorem minus_ok (p q : Row) : realize (minus p q)=realize p-realize q := by
  rw [minus,plus_ok,times_ok]
  simp [sub_eq_add_neg]

theorem shift_ok (i : ℕ) (p : Row) : realize (shift i p)=X^i*realize p := by
  induction i with
  | zero => simp [shift]
  | succ i ih => simp [shift,realize,ih,pow_succ',mul_assoc]

theorem product_ok (p q : Row) : realize (product p q)=realize p*realize q := by
  induction p with
  | nil => simp [product,realize]
  | cons a p ih =>
    simp only [product,plus_ok,times_ok,realize,ih,Rat.cast_zero,map_zero]
    ring

theorem diff_ok (p : Row) : realize (differential p)=derivative (realize p) := by
  induction p with
  | nil => simp [differential,realize]
  | cons a p ih => simp [differential,plus_ok,realize,ih,derivative_mul]

end Row

end ThreeBody.Space.RootSigns
