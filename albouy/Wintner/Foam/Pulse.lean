module

public import Foam.Multiplier

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

variable {z : ps} {c d : ℝ}

/-- A primitive with specified residue in one radical class.
The full derivative has zero residue. Its individual pieces need not. -/
def Pulse (z f : ps) (c : ℝ) := ∃ g : ps, Mark z (px*tick f) g ∧ PowerSeries.coeff 1 g=c

lemma Pulse.zero (z : ps) : Pulse z 0 0 := by
  refine ⟨0,?_,by rw [map_zero]⟩
  rw [tick,map_zero,mul_zero,mul_zero]
  exact Mark.zero _

lemma Pulse.add (k : Pulse z f c) (l : Pulse z g d) : Pulse z (f+g) (c+d) := by
  obtain ⟨v,h,e⟩ := k
  obtain ⟨w,j,r⟩ := l
  refine ⟨v+w,?_,by rw [map_add,e,r]⟩
  have a : tick (f+g)=tick f+tick g := by unfold tick;rw [map_add,mul_add]
  rw [a,mul_add]
  exact h.add j

lemma Pulse.scale (k : Pulse z f c) (r : ℝ) : Pulse z (pc r*f) (r*c) := by
  obtain ⟨v,h,e⟩ := k
  refine ⟨pc r*v,?_,by rw [PowerSeries.coeff_C_mul,e]⟩
  rw [tick_mul,show tick (pc r)=0 by rw [tick,PowerSeries.derivative_C,mul_zero],
      mul_zero,add_zero,mul_left_comm]
  exact h.scale (qC _)

lemma Pulse.measured (k : Pulse z f c) (u : Atom z) (n : z≠0) : Stack (px*tick f) := by
  obtain ⟨_,h,_⟩ := k
  exact h.stack u n

lemma Pulse.cancel_aux (k : Pulse z f c) (u : Atom z) (n : z≠0)
    (r : QuotientGerm a) (l : a≠0) (p : Stack (a*f)) : c=0 := by
  obtain ⟨v,h,e⟩ := k
  obtain ⟨w,j⟩ := p.mark z
  have t := j.step_mem u n r r.tick
  have m := t.scale qX
  rw [show px*step a (tick a) (a*f)=a*a*(px*tick f) by unfold step;rw [tick_mul];ring] at m
  have q := m.unique (h.scale (r.mul r)) u n
  rw [step,←pow_two,mul_comm (tick a) w] at q
  exact e.symm.trans (no_residue l q)

/-- Any linear combination absorbed in the radical field has zero extracted pulse. -/
theorem Pulse.cancel (k : Pulse z f c) (u : Atom z) (n : z≠0)
    (r : Stack a) (l : a≠0) (p : Stack (a*f)) : c=0 := by
  obtain ⟨q,b,y,s,v⟩ := r.multiplier l
  apply k.cancel_aux u n (qpoly q) (poly_ne y)
  rw [←v,mul_assoc]
  exact s.mul p

end Foam
