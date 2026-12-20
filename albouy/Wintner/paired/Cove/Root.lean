module

public import Cove.Site

@[expose] public section
noncomputable section
namespace Cove
open Set Filter Topology Brine Horizon Jetty Quay Moor Dune
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "hh" => (pc (1/2:ℝ))
variable {a b c h j k u M S t:ℝ} {e f:Stern.Edge} {X Y Z:Quay.Path}
variable {A B C F H P Q U V L R α β γ σ χ κ τ:ps} {n:ℕ}
open Stern
lemma inv_one (e₀:Safe e) : cc (beta e)=e.r⁻¹:=by
  have h:=congrArg cc (show denom e.path * invr e.path=1 from e₀.inverse)
  rw [map_mul,e₀.initial,map_one,one_mul] at h
  rw [beta,map_mul,PowerSeries.constantCoeff_C,h,mul_one]
lemma area_eq (d:e.Good) (l:Safe e) :
    (beta e)^2*((along e)^2+(side e)^2)=1 :=by
  have k:=d.length
  have p:=congrArg pc (show e.r^2*((e.a*e.x+e.b*e.y)/e.r^2)=e.a*e.x+e.b*e.y by field_simp)
  have q:=congrArg pc (show e.r^2*((e.x^2+e.y^2)/e.r^2)=e.x^2+e.y^2 by field_simp)
  rw [map_mul,map_pow,map_add,map_mul,map_mul] at p
  rw [map_mul,map_pow,map_add,map_pow,map_pow] at q
  have y:(along e)^2+(side e)^2=(pc e.r)^2*(denom e.path)^2:=by
    rw [l.square]
    simp only [poly,Edge.path,along,side,line]
    have f:=congrArg pc d.size
    rw [map_add,map_pow,map_pow,map_pow] at f
    linear_combination f-2*px*p-px^2*q
  rw [y,beta]
  have z:pc e.r⁻¹*invr e.path*(pc e.r*denom e.path)=1:=by
    rw [mul_mul_mul_comm,←map_mul,inv_mul_cancel₀ k.ne',map_one,one_mul,mul_comm,l.inverse]
  rw [←mul_pow,←mul_pow,z,one_pow]

lemma half_ne : hh≠0:=right_ne_zero_of_mul (show 2*hh≠0 by rw [twice];exact one_ne_zero)

lemma root_test (d:e.Good) (l:Safe e) (b:e.b≠0)
    (z:swell (beta e) (along e) (side e)=0) :
    4*e.a^2=e.b^2 ∧ e.det=0:=by
  have w:side e≠0:=by
    intro r
    have y:=congrArg cc r
    rw [side,Reed.cc_line,map_zero] at y
    exact b y
  have u:beta e≠0:=by intro r;have y:=area_eq d l;simp [r] at y
  have q:15*(beta e*along e)^2-3=0:=
    (mul_eq_zero.mp z).resolve_left (mul_ne_zero (mul_ne_zero half_ne (pow_ne_zero 5 u)) w)
  have y:3*beta e^2*(4*along e^2-side e^2)=0:=by linear_combination q-3*area_eq d l
  have a₀:(3:ps)≠0:=by intro e; have:=congrArg cc e;norm_num [map_ofNat] at this
  have r:=sub_eq_zero.mp ((mul_eq_zero.mp y).resolve_left (mul_ne_zero a₀ (pow_ne_zero 2 u)))
  have i:=congrArg cc r
  simp only [map_mul,map_pow,map_ofNat,along,side,Reed.cc_line] at i
  have j:=congrArg dc r
  have g:dc 4=0:=by rw [show (4:ps)=pc 4 by simp only [map_ofNat],Reed.dc_C]
  simp only [Reed.dc_mul,g,map_ofNat,Reed.dc_square,along,side,Reed.cc_line,Reed.dc_line,zero_mul,zero_add] at j
  refine ⟨i,?_⟩
  apply mul_left_cancel₀ b
  unfold Edge.det
  linear_combination e.x*i-e.a/2*j

end Cove
