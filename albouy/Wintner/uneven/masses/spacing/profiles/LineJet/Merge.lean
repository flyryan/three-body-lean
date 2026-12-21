module

public import LineJet.Character

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

/-- No order or uniqueness hypothesis is needed for soundness. The
calculator keeps the terms in increasing order to cancel on the fly. -/
abbrev Terms := List (ℕ × ℤ)

def value (E : Env) : Terms → ℝ
  | [] => 0
  | u::us => (u.2:ℝ)*read E u.1+value E us

def emit (n : ℕ) (k : ℤ) (r : Terms) : Terms :=
  if k=0 then r else (n,k)::r

def mergeHead (a : ℕ×ℤ) (l : Terms) (next : Terms→Terms) : Terms→Terms
  | [] => a::l
  | b::r =>
    if a.1=b.1 then emit a.1 (a.2+b.2) (next r)
    else if a.1<b.1 then a::next (b::r)
    else b::mergeHead a l next r

def merge : Terms → Terms → Terms
  | [] => id
  | a::l => mergeHead a l (merge l)

def push (i : ℕ) (a : ℤ) : Terms→Terms
  | [] => []
  | b::r => (i*b.1,a*b.2)::push i a r

def product : Terms → Terms → Terms
  | [],_ => []
  | a::l,r => merge (push a.1 a.2 r) (product l r)

variable (E : Env)

lemma value_emit (n : ℕ) (a : ℤ) (l : Terms) :
    value E (emit n a l)=(a:ℝ)*read E n+value E l := by
  by_cases i : a=0
  · simp [emit,i]
  rw [emit,ite_eq_right i,value]

lemma value_head (a : ℕ×ℤ) (l : Terms) (f : Terms→Terms)
    (h : ∀ r, value E (f r)=value E l+value E r) (r : Terms) :
    value E (mergeHead a l f r)=value E (a::l)+value E r := by
  induction r with
  | nil => simp [mergeHead,value]
  | cons b r ih =>
    rw [mergeHead]
    split
    next k => rw [value_emit,h,value,value,k,Int.cast_add]; ring
    split
    · rw [value,h];simp only [value];ring
    rw [value,ih];simp only [value];ring

lemma value_merge (l r : Terms) :
    value E (merge l r)=value E l+value E r := by
  induction l generalizing r with
  | nil => simp [merge,value]
  | cons a l ih => exact value_head E a l _ ih r

lemma value_push (i : ℕ) (a : ℤ) (l : Terms) :
    value E (push i a l)=(a:ℝ)*read E i*value E l := by
  induction l with
  | nil => simp [push,value]
  | cons b r ih =>
    simp only [push,value,Int.cast_mul,read_mul,ih]
    ring

lemma value_product (l r : Terms) :
    value E (product l r)=value E l*value E r := by
  induction l with
  | nil => simp [product,value]
  | cons a l ih => rw [product,value_merge,value_push,ih,value];ring

end LineJet
