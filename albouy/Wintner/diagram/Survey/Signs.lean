module

public import Compass.Exact

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

/-- Sign information for a real number. -/
def Reads (s : Ordering) (x : ℝ) : Prop :=
  match s with
  | .lt => x<0
  | .eq => x=0
  | .gt => 0<x

/-- Combining real numbers. The third argument is the sign of the
difference of their squares and is needed only if signs disagree. -/
def combine (a b : Ordering) (c : Unit → Ordering) : Ordering :=
  match a,b with
  | .lt,.gt => (c ()).swap
  | .gt,.lt => c ()
  | .eq,r => r
  | s,_ => s

variable {x y : ℝ} {a b : Ordering} {c : Unit → Ordering}

lemma reverse (h : Reads a x) : Reads a.swap (-x) := by
  cases a <;> simp [Reads] at * <;> assumption

lemma plus_minus (hx : 0<x) (hy : y<0)
    (h : Reads a (x^2-y^2)) : Reads a (x+y) := by
  have p : 0<x-y := sub_pos.mpr (lt_trans hy hx)
  rw [sq_sub_sq] at h
  cases a <;> simp only [Reads] at h ⊢
  · exact neg_of_mul_neg_left h p.le
  · exact (mul_eq_zero.mp h).resolve_right p.ne'
  exact pos_of_mul_pos_left h p.le

lemma combine_ok (p : Reads a x) (q : Reads b y)
    (r : Reads (c ()) (x^2-y^2)) : Reads (combine a b c) (x+y) := by
  cases a <;> cases b <;> simp only [Reads,combine] at p q ⊢
  · exact add_neg p q
  · rwa [q,add_zero]
  · have h:=reverse r
    rw [neg_sub] at h
    rw [add_comm]
    exact plus_minus q p h
  · rwa [p,zero_add]
  · rw [p,q,add_zero]
  · rwa [p,zero_add]
  · exact plus_minus p q r
  · rwa [q,add_zero]
  exact add_pos p q

lemma positive_scale (p : Reads a x) (q : 0<y) : Reads a (y*x) := by
  cases a <;> simp only [Reads] at p ⊢
  · exact mul_neg_of_pos_of_neg q p
  · rw [p,mul_zero]
  exact mul_pos q p

end Survey
