module

public import Dune.Answer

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
lemma dc_mul (A B:ps) : dc (A*B)=dc A*cc B+cc A*dc B:=by
  have q (C:ps) : cc (PowerSeries.derivative C)=dc C := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_derivative]
    simp
  rw [←q,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,q,q];ring

lemma dc_square (A:ps) : dc (A^2)=2*cc A*dc A:=by
  rw [sq,dc_mul];ring

lemma dc_C (a:ℝ) : dc (pc a)=0:=by simp

lemma dc_δ (A:ps) : dc (δ A)= -dc A:=by rw [δ_coeff];simp

lemma cc_δ (A:ps) : cc (δ A)=0:=by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,δ_coeff];simp

lemma ray_coeff (u:Ray A a h) : cc A=a ∧ dc A= -h*a:=by
  have p : cc A=a := by simpa using congrArg cc u
  have e:=congrArg dc u
  simp only [dc_mul,map_add,map_mul,map_one,dc_C,PowerSeries.coeff_one_X,
    PowerSeries.constantCoeff_X,PowerSeries.constantCoeff_C,p,PowerSeries.coeff_one] at e
  exact ⟨p,by norm_num at e;linarith⟩

lemma dc_line (a b:ℝ) : dc (line a b)=b:=by simp [line]
lemma cc_line (a b:ℝ) : cc (line a b)=a:=by simp [line]

end Reed
