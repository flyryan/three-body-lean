module

public import LineDigits.Pivots
public import LineDigits.Result
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace LineDigits
open Polynomial

variable {R : Type} [Field R] [CharZero R] {x y z : R} {u : Fin 6 → R}

/-- The determinant test in a six-dimensional input basis. -/
def flat (x y z : R) (u : Fin 6 → R) :=
  ∀ d : ℕ, 6≤d → d≤23 → (∑ i : Fin 6,u i * entry x y z d i.val)=0

omit [CharZero R] in
lemma flat.expanded (h : flat x y z u) {d : ℕ} (g : 6≤d) (l : d≤23) :
    u 0*entry x y z d 0 + u 1*entry x y z d 1 + u 2*entry x y z d 2 +
    u 3*entry x y z d 3 + u 4*entry x y z d 4 + u 5*entry x y z d 5 = 0 := by
  simpa [Fin.sum_univ_succ,add_assoc] using h d g l

lemma flat.t6 (h : flat x y z u) : u 3=0 := by
  have e:=h.expanded (d:=6) (by decide) (by decide)
  rw [pivot_value x y z p60,pivot_value x y z p61,pivot_value x y z p62,pivot_value x y z p63,pivot_value x y z p64,pivot_value x y z p65] at e
  norm_num at e
  exact e

lemma flat.t7 (h : flat x y z u) : u 4=0 := by
  have e:=h.expanded (d:=7) (by decide) (by decide)
  rw [h.t6,pivot_value x y z p70,pivot_value x y z p71,pivot_value x y z p72,pivot_value x y z p74,pivot_value x y z p75] at e
  norm_num at e
  exact e

lemma flat.t8 (h : flat x y z u) : u 5=0 := by
  have e:=h.expanded (d:=8) (by decide) (by decide)
  rw [h.t6,h.t7,pivot_value x y z p80,pivot_value x y z p81,pivot_value x y z p82,pivot_value x y z p85] at e
  norm_num at e
  exact e

lemma flat.passes (h : flat x y z u) : passes x y z (u 0) (u 1) (u 2) := by
  intro d l m
  have e:=h.expanded (by omega : 6≤d) m
  rw [h.t6,h.t7,h.t8,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero] at e
  exact e

theorem independent (hy : y ≠ 0) (h : flat x y z u) : u=0 := by
  obtain ⟨b,a,e⟩:=vanishing hy h.passes
  funext i
  have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases q with q|q|q|q|q|q <;> rw [q] <;> first | exact b | exact a | exact e | exact h.t6 | exact h.t7 | exact h.t8

#print axioms independent

end LineDigits
