module

public import Survey.Ops

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

variable {B : Ops α} {f : α → ℝ}

/-- A pair represents a+b√d. Redundant roots and rational square roots
are allowed, since every sign is checked in the real interpretation. -/
def extend (B : Ops α) (d : ℚ) : Ops (α × α) where
  lit := fun q => (B.lit q,B.lit 0)
  sub := fun x y => (B.sub x.1 y.1,B.sub x.2 y.2)
  add := fun x y => (B.add x.1 y.1,B.add x.2 y.2)
  scale := fun q x => (B.scale q x.1,B.scale q x.2)
  mul := fun x y => (B.add (B.mul x.1 y.1) (B.scale d (B.mul x.2 y.2)),
    B.add (B.mul x.1 y.2) (B.mul x.2 y.1))
  sign := fun x =>
    if d≤0 then B.sign x.1 else
      combine (B.sign x.1) (B.sign x.2) fun ()=>
        B.sign (B.sub (B.mul x.1 x.1) (B.scale d (B.mul x.2 x.2)))

noncomputable def read (f : α → ℝ) (d : ℚ) (x : α × α) : ℝ :=
  f x.1+√(d:ℝ)*f x.2

theorem Models.extend (h : Models B f) {d : ℚ} (p : 0≤d) :
    Models (Survey.extend B d) (read f d) := by
  have a : 0≤(d:ℝ) := by exact_mod_cast p
  constructor
  · intro q; simp [read,Survey.extend,h.lit]
  · intro x y; simp only [read,Survey.extend,h.sub];ring
  · intro x y; simp only [read,Survey.extend,h.add];ring
  · intro q x; simp only [read,Survey.extend,h.scale];ring
  · intro x y
    simp only [read,Survey.extend,h.add,h.mul,h.scale]
    linear_combination - f x.2*f y.2 * (Real.sq_sqrt a)
  intro x
  simp only [read,Survey.extend]
  split
  · rename_i b
    rw [le_antisymm b p,Rat.cast_zero,Real.sqrt_zero,zero_mul,add_zero]
    exact h.sign _
  rename_i b
  have w : 0<(d:ℝ) := by exact_mod_cast lt_of_not_ge b
  refine combine_ok (h.sign _) (positive_scale (h.sign _) (Real.sqrt_pos.mpr w)) ?_
  have t:=h.sign (B.sub (B.mul x.1 x.1) (B.scale d (B.mul x.2 x.2)))
  rw [h.sub,h.mul,h.scale,h.mul] at t
  rw [mul_pow,Real.sq_sqrt a,sq,sq]
  exact t

end Survey
