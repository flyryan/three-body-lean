module

public import Quay.Track

@[expose] public section
noncomputable section
namespace Quay
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "fn" => (ℝ→ℝ)
variable {f g h k : fn} {A B C E F K H : ps} {x a b c : ℝ}
variable {X Y:Path} {i j o l f' g' i' j':fn}
variable {U V:Mat}
variable {Z:Path}
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))

lemma ray_zero (h:Ray A x a) : cc A=x := by
  have p:=congrArg cc h
  simpa using p

lemma ray_unit (a:ℝ) : 1+pc a*px ≠ 0 := by
  intro h
  have p:=congrArg cc h
  simp at p

lemma ray_force (h:Ray A x a) : pc x*(δ A-A)+A^2=0 := by
  have r:=(congrArg δ h)
  rw [δ_mul,δ_fixed,δ_add,δ_one,δ_mul,δ_fixed,δ_X] at r
  apply (mul_left_cancel₀ (ray_unit a))
  unfold Ray at h
  linear_combination pc x*r+A*h

lemma rays (h:Ray A (2/3) x) (i:Ray B 1 a) (j:Ray C 1 b) : Coefficients A B C := by
  have u:=ray_force h
  have v:=ray_force i
  have w:=ray_force j
  norm_num at u v w
  constructor
  · have v₀ : 3*pc (2/3)=2 := by
      simpa only [map_mul,map_ofNat] using congrArg pc (show (3:ℝ)*(2/3)=2 by norm_num)
    linear_combination 3*u-(δ A-A)*v₀
  · linear_combination v
  · linear_combination w

lemma diff_nonzero (h:Ray A (2/3) x) (i:Ray B 1 a) : cc (A-B)≠0 := by
  rw [map_sub,ray_zero h,ray_zero i];norm_num

lemma diff_valid (h:Ray A (2/3) x) (i:Ray B 1 a) (j:Ray C 1 b) :
    cc (3*(A-B)*(C-A) - pc (1/2)*A^2)≠0 := by
  simp only [map_sub,map_mul,map_ofNat,map_pow,ray_zero h,ray_zero i,ray_zero j,
    PowerSeries.constantCoeff_C]
  norm_num

end Quay
