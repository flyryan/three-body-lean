module

public import LineLanes.Rank

@[expose] public section
namespace LineLanes
open Data



/-- Addresses store a component and the exponents of k,n,w, with respective
strides 1458,1,18,162. Only the triangular part is in the test. -/
def part (i : ℕ) := i / 1458
def ix (i : ℕ) := i % 18
def iy (i : ℕ) := i / 18 % 9
def iz (i : ℕ) := i / 162 % 9
def weight (i : ℕ) := ix i + 2 * iy i + 2 * iz i
def degree (i : ℕ) := weight i + if part i = 1 then 0 else 1
def legal (i : ℕ) : Bool := i < 4374 && degree i ≤ 17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma list_eq : (List.range 4374).filter legal = keys := by decide +kernel

def light (p : Bundle) (d : ℕ) : Bool :=
  p.1.all (fun a=>a.1<4374 && degree a.1 ≤ d) &&
  p.2.all (fun j=>j<1458 && weight j+d ≤ 17)

def budget : ℕ → List Bundle → Bool
  | _,[]=>true
  | d,p::s=>light p d && budget (d+1) s

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma bounded : budget 3 laws = true := by decide +kernel

end LineLanes
