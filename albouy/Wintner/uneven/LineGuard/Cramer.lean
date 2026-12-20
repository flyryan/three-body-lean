module

public import LineGuard.Place
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

/-! Recovering the masses from two gaps and the central multiplier.
The first mass is fixed by scaling and the first gap by choice of unit. -/

structure Centrality (x y l a b c d : ℝ) : Prop where
  first : 2 < x
  last : x < y
  row1 : -a/4 + c/(x-2)^2 + d/(y-2)^2 = b/4 + c/x^2 + d/y^2 - 2*l
  row2 : -a/x^2 - b/(x-2)^2 + d/(y-x)^2 = b/4 + c/x^2 + d/y^2 - x*l
  row3 : -a/y^2 - b/(y-2)^2 - c/(y-x)^2 = b/4 + c/x^2 + d/y^2 - y*l

structure Edges (R : Type) where
  P : R
  Q : R
  R' : R
  S : R
  T : R
  U : R

namespace Edges
variable {R : Type} [Field R]

def form (x y : R) : Edges R :=
  ⟨1/4, 1/x^2, 1/y^2, 1/(x-2)^2, 1/(y-2)^2, 1/(y-x)^2⟩

variable (v : Edges R)

def pf := v.P*v.U - v.Q*v.T + v.R'*v.S

def den := v.U-v.T+v.S

def origin (x y l a : R) := ((2*v.U-x*v.T+y*v.S)*l-v.pf*a)/v.den

def B (x y l a : R) :=
  let w := v.origin x y l a
  (v.U*w - v.R'*(w-x*l) + v.Q*(w-y*l))/v.pf

def C (x y l a : R) :=
  let w := v.origin x y l a
  (-v.T*w + v.R'*(w-2*l) - v.P*(w-y*l))/v.pf

def D (x y l a : R) :=
  let w := v.origin x y l a
  (v.S*w - v.Q*(w-2*l) + v.P*(w-x*l))/v.pf

theorem recover (x y l a b c d w : R) (hd : v.den ≠ 0) (hp : v.pf ≠ 0)
    (e₀ : v.P*b + v.Q*c + v.R'*d = w)
    (e₁ : -v.P*a + v.S*c + v.T*d = w-2*l)
    (e₂ : -v.Q*a - v.S*b + v.U*d = w-x*l)
    (e₃ : -v.R'*a - v.T*b - v.U*c = w-y*l) :
    b = v.B x y l a ∧ c = v.C x y l a ∧ d = v.D x y l a := by
  have h : w = v.origin x y l a := by
    unfold origin
    rw [eq_div_iff hd]
    unfold pf den
    linear_combination -v.U*e₁ + v.T*e₂ - v.S*e₃
  unfold B C D
  rw [← h]
  refine ⟨?_,?_,?_⟩
  · rw [eq_div_iff hp]
    unfold pf
    linear_combination v.U*e₀ - v.R'*e₂ + v.Q*e₃
  · rw [eq_div_iff hp]
    unfold pf
    linear_combination -v.T*e₀ + v.R'*e₁ - v.P*e₃
  · rw [eq_div_iff hp]
    unfold pf
    linear_combination v.S*e₀ - v.Q*e₁ + v.P*e₂

end Edges

end LineGuard
