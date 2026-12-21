module

public import LinePath.Normalize

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

/-- Dyadic midpoint and absolute error, both in units of 2^(-256).
The flag is false if a denominator could have been zero. -/
structure Ball where
  c : ℤ
  r : ℤ
  ok : Bool

def unit : ℤ := 2^256
def K : ℝ := unit

lemma positive_unit : 0<unit := by unfold unit; positivity
lemma kpos : 0<K := Int.cast_pos.mpr positive_unit

def exact (c : ℤ) : Ball := ⟨c,0,true⟩
def count (k : ℕ) := exact (unit*k)
instance : Zero Ball := ⟨exact 0⟩
instance : One Ball := ⟨exact unit⟩
instance : Neg Ball := ⟨fun b=>⟨-b.c,b.r,b.ok⟩⟩
instance : Add Ball :=
  ⟨fun p q=>⟨p.c+q.c,p.r+q.r,p.ok && q.ok⟩⟩
instance : Sub Ball :=
  ⟨fun p q=>⟨p.c-q.c,p.r+q.r,p.ok && q.ok⟩⟩

def empty (p : Ball) := p.r == 0 && p.c == 0
def product (p q : Ball) : Ball :=
  ⟨(p.c*q.c)/unit,(|p.c| * q.r+|q.c| * p.r+p.r*q.r)/unit+2,p.ok && q.ok⟩

instance : Mul Ball :=
  ⟨fun p q=>if empty p then ⟨0,0,p.ok⟩ else if empty q then ⟨0,0,q.ok⟩ else product p q⟩

def quotient (p q : Ball) : Ball :=
  let u := (unit*p.c)/q.c
  let d := |q.c|-q.r
  ⟨u,(unit*p.r+|u| * q.r+|q.c|)/d+1,p.ok && q.ok && decide (0<d)⟩
instance : Div Ball := ⟨quotient⟩

def Covers (p : Ball) (x : ℝ) := p.ok=true → |K*x-p.c|≤(p.r:ℝ)
def away (p : Ball) := p.ok && decide (p.r< |p.c|)
def pos (p : Ball) := p.ok && decide (p.r<p.c)
def neg (p : Ball) := p.ok && decide (p.r< -p.c)

namespace Covers
variable {p q : Ball} {x y : ℝ}

lemma zero : Covers 0 0 := by
  intro _
  change |K*0-↑(0:ℤ)| ≤ ↑(0:ℤ)
  simp

lemma one : Covers 1 1 := by
  intro _
  change |K*1-(unit:ℝ)| ≤ ↑(0:ℤ)
  simp [K]

lemma nat (j : ℕ) : Covers (count j) (j:ℝ) := by
  intro _
  simp [count,exact,K]

lemma cut (t : ℤ) : Covers (exact t) (t/K) := by
  intro _
  simp [exact,mul_div_cancel₀ _ kpos.ne']

lemma positive (p₀ : Covers p x) (ok : pos p=true) : 0<x := by
  obtain ⟨g,t⟩:=Bool.and_eq_true_iff.mp ok
  have e : (p.r:ℝ)<p.c:=by exact_mod_cast of_decide_eq_true t
  apply pos_of_mul_pos_right _ kpos.le
  linarith [(abs_le.mp (p₀ g)).1]

lemma negative (p₀ : Covers p x) (ok : neg p=true) : x<0 := by
  obtain ⟨g,t⟩:=Bool.and_eq_true_iff.mp ok
  have e : (p.r:ℝ)< -p.c:=by exact_mod_cast of_decide_eq_true t
  apply neg_of_mul_neg_right _ kpos.le
  linarith [(abs_le.mp (p₀ g)).2]

lemma nonzero (p₀ : Covers p x) (ok : away p=true) : x≠0 := by
  obtain ⟨g,t⟩:=Bool.and_eq_true_iff.mp ok
  rintro rfl
  have e : (p.r:ℝ)< |(p.c:ℝ)|:=by exact_mod_cast of_decide_eq_true t
  exact (not_le.mpr e) (by simpa using p₀ g)

lemma vanishes (p₀ : Covers p x) (ok : p.ok=true) (e : empty p=true) : x=0 := by
  simp only [empty,Bool.and_eq_true,beq_iff_eq] at e
  have h:=p₀ ok
  rw [e.1,e.2] at h
  rw [Int.cast_zero,sub_zero,abs_nonpos_iff] at h
  exact (mul_eq_zero.mp h).resolve_left kpos.ne'

lemma add (a : Covers p x) (b : Covers q y) : Covers (p+q) (x+y) := by
  intro v
  obtain ⟨u,w⟩:=Bool.and_eq_true_iff.mp (show (p.ok && q.ok)=true from v)
  change |K*(x+y)-↑(p.c+q.c)| ≤ ↑(p.r+q.r)
  push_cast
  rw [mul_add,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (a u) (b w))

lemma sub (a : Covers p x) (b : Covers q y) : Covers (p-q) (x-y) := by
  intro v
  obtain ⟨u,w⟩:=Bool.and_eq_true_iff.mp (show (p.ok && q.ok)=true from v)
  change |K*(x-y)-↑(p.c-q.c)| ≤ ↑(p.r+q.r)
  push_cast
  rw [mul_sub,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (a u) (b w))

lemma opp (a : Covers p x) : Covers (-p) (-x) := by
  intro v
  change |K*(-x)-↑(-p.c)| ≤ ↑p.r
  rw [Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]
  exact a v

end Covers

end LineBox
