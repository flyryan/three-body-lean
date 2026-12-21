module

public import LineLanes.Weights

@[expose] public section
namespace LineLanes
open Data



/-- Values on the coordinate slots at k=1 and k=−5, with n=w=0. -/
def phi (j : ℕ) : ℤ :=
  if iy j + iz j = 0 then if part j=0 then 0 else if part j=1 then -24 else 25
  else 0

def vbase (j : ℕ) : ℤ :=
  if part j=0 then 0 else if part j=1 then 24 else 333

def psi (j : ℕ) : ℤ :=
  if iy j + iz j = 0 then vbase j * (-5:ℤ) ^ ix j else 0

/-- The derivative at the second point in the tangent direction
(1,0,−1/2), after multiplying by 3330. -/
def chi (j : ℕ) : ℤ :=
  if iy j ≠ 0 then 0
  else if iz j = 0 then
    (if part j = 0 then -11988 else if part j = 1 then 15944 else 0) * (-5:ℤ)^ix j -
    666 * vbase j * ix j * (-5:ℤ)^ix j
  else if iz j = 1 then (-1665) * vbase j * (-5:ℤ) ^ ix j
  else 0

def testNull (x : ℕ → ℤ) (j : ℕ) : Equation → ℤ
  | []=>0
  | (i,a)::s => a*x (i+j) + testNull x j s

def validNull (x : ℕ → ℤ) : Bool :=
  laws.all fun p=>testNull x 0 p.1 == 0

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

theorem one : validNull phi := by decide +kernel
theorem two : validNull psi := by decide +kernel
theorem three : validNull chi := by decide +kernel

end LineLanes
