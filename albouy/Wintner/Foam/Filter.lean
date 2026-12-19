module

public import Foam.Atoms

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

def step (a b f : ps) := a*tick f-b*f

variable {z : ps}

lemma Atom.of_component (u : Atom z) (k : z≠0) (v : component z f) : Atom f := by
  apply u.self.pull (mul_ne_zero k k)
  rw [mul_mul_mul_comm]
  exact QuotientGerm.mul v v

lemma component.step_mem (v : component z f) (u : Atom f)
    (h : QuotientGerm a) (k : QuotientGerm b) : component z (step a b f) :=
  ((change u v).scale h).sub (v.scale k)

lemma Atom.stepped (u : Atom f) (h : QuotientGerm a) (k : QuotientGerm b) :
    component f (step a b f) :=
  component.step_mem u.self u h k

lemma component.chain (v : component z f) (u : component g f) (n : f≠0)
    (a : Atom f) : component z g := by
  apply a.self.pull (mul_ne_zero n n)
  rw [show f*f*(z*g)=z*f*(g*f) by ring]
  exact QuotientGerm.mul v u

lemma step_add (a b f g : ps) : step a b (f+g) = step a b f + step a b g := by
  unfold step tick
  rw [map_add];ring

lemma step_kill (f : ps) : step (f*f) (f*tick f) f = 0 := by
  unfold step;ring

lemma step_proportional (n : f≠0) (e : step (f*f) (f*tick f) g=0) :
    ∃ c : ℝ, g=pc c*f := by
  apply proportional n
  apply mul_left_cancel₀ n
  unfold step at e
  linear_combination e

/-- Finite sum omitting the chosen radical class. We keep a length for descent. -/
inductive Shade (z : ps) : ℕ → ps → Prop
| nil : Shade z 0 0
| cons {n : ℕ} {f g : ps} (v : Atom f) (o : component z f → f=0)
    (s : Shade z n g) : Shade z (n+1) (f+g)

variable {n : ℕ}

lemma Shade.reduce (s : Shade z n g) (h : QuotientGerm a) (k : QuotientGerm b) :
    Shade z n (step a b g) := by
  induction s with
  | nil => simpa [step,tick] using (nil (z:=z))
  | @cons i f g u o _ ih =>
    rw [step_add]
    have v := u.stepped h k
    by_cases d : f=0
    · subst f
      rw [show step a b 0=0 by simp [step,tick]]
      exact cons qzero.atom (fun _ => rfl) ih
    have e := Atom.of_component u d v
    refine cons e (fun t => ?_) ih
    by_contra w
    exact d (o (t.chain v w e))

lemma Shade.zero (s : Shade z n g) (u : Atom z) (k : z≠0)
    (h : component z g) : g=0 := by
  induction n generalizing g with
  | zero => cases s; rfl
  | succ i ih =>
    cases s with | @cons _ f g v o r =>
     by_cases n : f=0
     · rw [n,zero_add] at h ⊢
       exact ih r h
     have p := h.step_mem (Atom.of_component u k h) v.self v.mate
     have j := r.reduce v.self v.mate
     rw [step_add,step_kill,zero_add] at p
     have q := ih j p
     have q' : step (f*f) (f*tick f) (f+g) = 0 := by rw [step_add,step_kill,q,add_zero]
     obtain ⟨c,l⟩ := step_proportional n q'
     by_contra z'
     have t : pc c≠0 := left_ne_zero_of_mul (l ▸ z' : pc c*f≠0)
     apply n
     apply o
     apply (qC c).pull t
     rw [mul_left_comm,←l]
     exact h

end Foam
