module

public import Foam.Stack

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

variable {z u v : ps}

/-- The selected part of a finite radical sum. -/
def Mark (z f g : ps) : Prop := component z g ∧ ∃ n, Shade z n (f-g)

lemma Mark.all (h : component z f) : Mark z f f :=
  ⟨h,0,by rw [sub_self];exact .nil⟩

lemma Mark.none (h : Atom f) (e : ¬component z f) : Mark z f 0 := by
  refine ⟨component.zero _,1,?_⟩
  rw [sub_zero]
  simpa only [add_zero] using Shade.cons h (fun t => (e t).elim) (Shade.nil (z:=z))

lemma Mark.atom (z : ps) (h : Atom f) : ∃ g, Mark z f g := by
  by_cases t : component z f
  · exact ⟨f,all t⟩
  exact ⟨0,none h t⟩

lemma Mark.zero (z : ps) : Mark z 0 0 := all (component.zero _)

lemma Mark.add (k : Mark z f g) (h : Mark z u v) : Mark z (f+u) (g+v) := by
  obtain ⟨n,d⟩ := k.2
  obtain ⟨j,c⟩ := h.2
  refine ⟨k.1.add h.1,n+j,?_⟩
  rw [show f+u-(g+v)=f-g+(u-v) by ring]
  exact d.add c

lemma Stack.mark (k : Stack f) (z : ps) : ∃ g, Mark z f g := by
  induction k with
  | nil => exact ⟨_,Mark.zero _⟩
  | cons h _ ih =>
    obtain ⟨u,v⟩ := Mark.atom z h
    obtain ⟨g,t⟩ := ih
    exact ⟨_,v.add t⟩

lemma Mark.stack (k : Mark z f g) (d : Atom z) (n : z≠0) : Stack f := by
  obtain ⟨i,v⟩ := k.2
  rw [←sub_add_cancel f g]
  exact v.pack.add (Atom.of_component d n k.1).pack

lemma Mark.step_mem (k : Mark z f g) (d : Atom z) (n : z≠0)
    (h : QuotientGerm a) (l : QuotientGerm b) : Mark z (step a b f) (step a b g) := by
  obtain ⟨j,t⟩ := k.2
  refine ⟨k.1.step_mem (Atom.of_component d n k.1) h l,j,?_⟩
  have e : step a b (f-g) = step a b f-step a b g := by
    unfold step tick
    rw [map_sub]; ring
  rw [←e]; exact t.reduce h l

lemma Mark.scale (k : Mark z f g) (h : QuotientGerm a) : Mark z (a*f) (a*g) := by
  obtain ⟨j,t⟩ := k.2
  refine ⟨k.1.scale h,j,?_⟩
  rw [←mul_sub]
  simpa only [step,zero_mul,neg_mul,sub_neg_eq_add,zero_add] using t.reduce qzero h.neg

lemma Mark.sub (k : Mark z f g) (h : Mark z u v) : Mark z (f-u) (g-v) := by
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using k.add (h.scale qone.neg)

lemma Mark.unique (k : Mark z f g) (h : Mark z f v) (d : Atom z) (n : z≠0) : g=v := by
  obtain ⟨l,p⟩ := (k.sub h).2
  rw [sub_self,zero_sub] at p
  have t := p.zero d n (by simpa only [neg_mul,one_mul] using (k.1.sub h.1).scale qone.neg)
  exact sub_eq_zero.mp (neg_eq_zero.mp t)

end Foam
