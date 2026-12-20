module

public import Reed.Linear

@[expose] public section
noncomputable section
namespace Reed
open Set Filter Topology Four Tilt Ferry Brine Skiff Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
variable {A B C E F P Q T H : ps} {a b j c h t : ℝ}
@[local simp] lemma cc_two : cc 2=2 := by
  rw [show (2:ps)=1+1 by norm_num,map_add,map_one];norm_num
@[local simp] lemma dc_two : dc 2=0 := by
  rw [show (2:ps)=1+1 by norm_num,map_add];simp
@[local simp] lemma cc_six : cc 6=6 := by
  rw [show (6:ps)=↑(6:ℕ) by norm_num,map_natCast];norm_num
@[local simp] lemma dc_six : dc 6=0 := by
  rw [show (6:ps)=↑(6:ℕ) by norm_num,←map_natCast (PowerSeries.C (R:=ℝ)) 6,dc_C]

lemma response (v:Coasting A B C P Q T H) (u:Ray A (2/3) h)
    (y:Ray B 1 j) (z:Ray C 1 j) (f:dc H=0) (m:dc T= -3*j*cc T) (n:h≠j):
    cc T=0:=by
  obtain ⟨a,b⟩:=ray_coeff u
  obtain ⟨c,d⟩:=ray_coeff y
  obtain ⟨e,g⟩:=ray_coeff z
  have r : cc P= -3/2*cc T:=by
    have s:=congrArg cc v.speed
    norm_num [cc_δ,a] at s
    linarith
  have i : cc Q= -9/10*cc T:=by
    have s:=congrArg cc v.axis
    norm_num [cc_δ,a,e,r] at s
    linarith
  have l : dc P=(6*h+9*j)/5*cc T:=by
    have s:=congrArg dc v.speed
    norm_num [dc_mul,dc_δ,a,b,m,r] at s
    linarith
  have k : dc Q=9*h/10*cc T:=by
    have s:=congrArg dc v.axis
    norm_num [dc_mul,dc_δ,a,b,l,i,e,g] at s
    linarith
  have s:=congrArg dc v.balance
  norm_num [Jetty.gap,Jetty.first,dc_mul,dc_square,a,b,c,d,e,g,i,k,l,r,f,m] at s
  apply (mul_eq_zero.mp (show (h-j)*cc T=0 by linarith)).resolve_left (sub_ne_zero.mpr n)

end Reed
