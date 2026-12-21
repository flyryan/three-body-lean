module

public import LineGram.Tension

@[expose] public section
namespace LineGram
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts Finset
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


variable {F : Frame} {m : Col}
local notation "u" => share F m
local notation "Y" => left F m
local notation "Z" => right F m
local notation "A" => F.params m
local notation "P" => spread F m
local notation "T" => tension F m
local notation "R" => inertia F m


lemma flipY (h : Chart F m) : G m Y F.Y=P := by
  unfold spread
  conv => rhs; arg 3; rw [left]
  rw [minusR,scaleR,sym m Y F.X,left_perp h,mul_zero,sub_zero]

lemma flipZ (h : Chart F m) : G m Y F.Z= -T := by
  rw [←negative_cross]
  conv => rhs; arg 3; rw [right]
  rw [plusR,scaleR,sym m Y F.X,left_perp h,mul_zero,add_zero]

lemma flipZY (h : Chart F m) : G m Z F.Y= -T := by
  rw [←negative_cross,sym m Y Z]
  conv => rhs; arg 3; rw [left]
  rw [minusR,scaleR,sym m Z F.X,right_perp h,mul_zero,sub_zero]

lemma flipZZ (h : Chart F m) : G m Z F.Z=R := by
  unfold inertia
  conv => rhs; arg 3; rw [right]
  rw [plusR,scaleR,sym m Z F.X,right_perp h,mul_zero,add_zero]

lemma yz (h : Chart F m) : G m F.Y F.Z= -T-u^2*G m F.X F.X := by
  have a:=flipZ h
  rw [left,minus,scale,xZ h] at a
  linear_combination a

lemma zz (h : Chart F m) : G m F.Z F.Z=R+u^2*G m F.X F.X := by
  have a:=flipZZ h
  rw [right,plus,scale,xZ h] at a
  linear_combination a

lemma zf (h : Chart F m) :
    G m F.Z (gravity m F.X F.Z)=(A).n*T-(A).k*R-u^2*G m F.X F.X := by
  have a : G m Z (gravity m F.X F.Z)=(A).n*T-(A).k*R := by
    rw [Chart.next F m,plusR,plusR,scaleR,scaleR,scaleR,sym m Z F.X,right_perp h,
      flipZY h,flipZZ h]
    ring1
  rw [right,plus,scale,mirror m F.X F.X F.Z,h.inward,negR,sym m F.Z F.X,xZ h] at a
  linear_combination a

end

end LineGram
