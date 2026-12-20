module

public import LineOpen.Forces

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}
variable {X T Y : α→Vec ℝ} {x t y : Vec ℝ} {m : α→Vec ℝ} {μ : Vec ℝ}
  {l : α→ℝ} {b : ℝ}

namespace Edges
variable (e : Edges W X x) (z : Vals W X x) (r : Vals W m μ)
  (s : Vals W T t) (c : W.sends l b)

include e z r s in
theorem bent :
    W.sends (fun a=>bend (X a) (T a) (gravity (m a) (X a))) (bend x t (gravity μ x)) :=
  z.det s (e.grav r s)

include e z r s in
theorem cubic :
    W.sends (fun a=>knot (X a) (T a) (pair (m a) (X a))) (knot x t (pair μ x)) :=
  (z.det s (e.coupled z r s s)).div (num W 8)

include e r c in
theorem tangent_at (p : Vals W Y y) :
    Vals W (fun a=>tangent (Y a) (gravity (m a) (X a)) (l a))
      (tangent y (gravity μ x) b) :=
  (e.grav r p).add (Vals.smul c p)

include e r in
theorem trace_at :
    W.sends (fun a=>tr (gravity (m a) (X a))) (tr (gravity μ x)) := by
  have p (i : Label) : Vals W (fun _=>axisAt i) (axisAt i) := by
    intro j
    by_cases h : i=j
    · simpa only [axisAt,ite_eq_left h] using W.one
    · simpa only [axisAt,ite_eq_right h] using W.zero
  exact ((e.grav r (p 1) 1).add (e.grav r (p 2) 2)).add (e.grav r (p 3) 3)

include e z r s c in
theorem obstruct :
    W.sends (fun a=>obstruction (X a) (T a) (gravity (m a) (X a)) (pair (m a) (X a)) (l a))
      (obstruction x t (gravity μ x) (pair μ x) b) := by
  have j := e.coupled z r s s
  have k := e.tangent_at r c s
  have w := (((z.det s (e.tangent_at r c j)).neg.div (num W 96)).add
    ((z.det s (e.coupled z r s k)).div (num W 20))).add ((z.det k j).div (num W 16))
  have rat := (((num W 7).mul ((e.trace_at r).add c)).add ((num W 37).mul c)).div (num W 60)
  exact w.sub (rat.mul (e.cubic z r s))

end Edges

end LineOpen
