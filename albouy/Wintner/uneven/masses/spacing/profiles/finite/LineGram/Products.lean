module

public import LineGram.Coordinates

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

local notation "H" => pair m F.X

lemma projectY (F : Frame) (m V : Col) :
    G m F.Y V=G m (left F m) V + share F m * G m F.X V := by
  rw [left,minus,scale,sub_add_cancel]

lemma projectZ (F : Frame) (m V : Col) :
    G m F.Z V=G m (right F m) V - share F m * G m F.X V := by
  rw [right,plus,scale,add_sub_cancel_right]

lemma source1 (h : Chart F m) :
    G m F.X (H F.Y F.Y)= -T-u^2*G m F.X F.X := by
  rw [surface,tilt_x,h.width,yz h]

lemma source2 (h : Chart F m) :
    G m F.X (H F.Y F.Z)=R+u^2*G m F.X F.X := by
  rw [surface,tilt_x,h.width,zz h]

lemma source3 (h : Chart F m) :
    G m F.X (H F.Z F.Z)=(A).n*T-(A).k*R-u^2*G m F.X F.X := by
  rw [surface,tilt_x,zf h]

lemma first_moment (h : Chart F m) (a : (A).a=0) (d : (A).d=0) :
    (A).p*P = u*(T-R) := by
  have z : G m Z (H F.Y F.Y) = 0 := by
    rw [h.square,a,zero_smul,add_zero,scaleR,sym m Z,right_perp h,mul_zero]
  have y : G m Y (H F.Y F.Z) = (A).p*P := by
    rw [Chart.mixed F m,d,zero_smul,add_zero,plusR,scaleR,scaleR,sym m Y F.X,
      left_perp h,flipY h,mul_zero,zero_add]
  have v:=surface m F.X F.Y F.Y F.Z
  rw [projectY,projectZ,source1 h,source2 h,y,z] at v
  linear_combination v

lemma second_moment (h : Chart F m) (d : (A).d=0) :
    (A).l*P=((A).e-(A).p)*T+u*(((A).k-1)*R-(A).n*T) := by
  have z : G m Z (H F.Y F.Z) = -(A).p*T := by
    rw [Chart.mixed F m,d,zero_smul,add_zero,plusR,scaleR,scaleR,sym m Z F.X,
      right_perp h,flipZY h,mul_zero,zero_add,mul_neg,neg_mul]
  have y : G m Y (H F.Z F.Z) = (A).l*P-(A).e*T := by
    rw [Chart.last F m,plusR,plusR,scaleR,scaleR,scaleR,sym m Y F.X,
      left_perp h,flipY h,flipZ h,mul_zero,zero_add,mul_neg,sub_eq_add_neg]
  have v:=surface m F.X F.Z F.Y F.Z
  have eq : H F.Z F.Y=H F.Y F.Z := LineGuard.pair_comm ..
  rw [eq,projectY,projectZ,source2 h,source3 h,y,z] at v
  linear_combination v

end

end LineGram
