module

public import Foam.Fraction

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

/-- Single radical terms, recognized by their square. -/
def Atom (f : ps) : Prop := QuotientGerm (f*f)

lemma QuotientGerm.atom (x : QuotientGerm f) : Atom f := x.mul x
lemma QuotientGerm.tick (x : QuotientGerm f) : QuotientGerm (Foam.tick f) := qX.mul x.derive

lemma Atom.mul (x : Atom f) (y : Atom g) : Atom (f*g) := by
  rw [Atom,mul_mul_mul_comm]
  exact QuotientGerm.mul x y

lemma Atom.self (x : Atom f) : QuotientGerm (f*f) := x

lemma Atom.mate (x : Atom f) : QuotientGerm (f*tick f) := by
  have t := (qC (1/2)).mul x.self.tick
  rw [tick_mul] at t
  convert t using 1
  have eq : pc (1/2) + pc (1/2) = (1:ps) := by
    rw [←map_add, show (1:ℝ)/2+1/2=1 by ring,map_one]
  linear_combination -(f*tick f)*eq

lemma Atom.derive (x : Atom f) : Atom (tick f) := by
  by_cases n : f=0
  · rw [n,tick,map_zero,mul_zero]
    exact qzero.atom
  apply x.self.pull (mul_ne_zero n n)
  rw [mul_mul_mul_comm]
  exact x.mate.mul x.mate

/-- The component carried by a fixed radical z is characterized by
rationality after multiplication by z. -/
def component (z x : ps) := QuotientGerm (z*x)
variable {z : ps}

lemma component.zero (z : ps) : component z 0 := by rw [component,mul_zero];exact qzero
lemma component.scale (v : component z f) (x : QuotientGerm a) : component z (a*f) := by
  rw [component,mul_left_comm]
  exact x.mul v
lemma component.add (v : component z f) (u : component z g) : component z (f+g) := by
  rw [component,mul_add]
  exact QuotientGerm.add v u
lemma component.sub (v : component z f) (u : component z g) : component z (f-g) := by
  rw [component,mul_sub]
  exact QuotientGerm.sub v u
lemma component.change (x : Atom f) (v : component z f) : component z (tick f) := by
  by_cases n : f=0
  · rw [n,tick,map_zero,mul_zero];exact zero _
  apply x.self.pull (mul_ne_zero n n)
  rw [show f*f*(z*tick f)=z*f*(f*tick f) by ring]
  exact QuotientGerm.mul v x.mate

end Foam
