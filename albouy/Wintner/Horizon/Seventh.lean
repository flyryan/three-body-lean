module

public import Horizon.FifthPower

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt

open scoped Classical
variable {m : Label → ℝ} {u b : Row Label ℝ} {n x y z : V ℝ}
  {A B : Kernel ℝ} {i j : Label} {g : Profile} {c k : ℝ}

lemma seventh (d : Branch g (denom g) (invr g)) :
    poly g * invr g^7=invr g^5 := by
  rw [←d.square,show (7:ℕ)=2+5 by decide,pow_add,←mul_assoc,←mul_pow,d.inverse]
  simp

def upper (a b h r : ℝ) (g : Profile) : ℝ[X] :=
  curve g * (C 4 * (C a - X*C h) + (C a-X*C b)) -
    C 5 * tangent g * ((C a-X*C b)-X*(C h-X*C r))

lemma upper_head (d : Branch g (denom g) (invr g)) (a b h r : ℝ) :
    (upper a b h r g : ps)*invr g^7 =
    4*(steep g*pc a-px*(steep g*pc h))+
      ((steep g*pc a-5*(angle g*pc a-px*(angle g*pc h)))-
        px*(steep g*pc b-5*(angle g*pc b-px*(angle g*pc r)))) := by
  simp only [upper,coe_sub,coe_add,coe_mul,coe_C,coe_X,curve_series,tangent_series,
    steep,angle]
  simp only [map_ofNat]
  linear_combination (4*(pc a-px*pc h)+(pc a-px*pc b))*seventh d

lemma factor_upper {s k a b : ℝ} {z : ℂ} (r₀ : z.im≠0)
    (q : aeval z (curve g)=0) (p : aeval z (upper (s*a) (s*b) ((1+k*s)*a) ((1+k*s)*b) g)=0) :
    a=0 ∧ b=0 := by
  rw [upper,map_sub,map_mul,q,zero_mul,zero_sub,neg_eq_zero,map_mul,map_mul] at p
  have e := (mul_eq_zero.mp p).resolve_left (mul_ne_zero (by simp) (tangent_ne r₀ g))
  simp only [map_sub,map_mul,aeval_X,aeval_C,algR] at e
  push_cast at e
  have f : ((s:ℂ)-z*(1+k*s))*(a-z*b)=0 := by linear_combination e
  rcases mul_eq_zero.mp f with t|t
  · have u := vanish_linear (x:=s) (y:=-(1+k*s)) r₀ (by push_cast;linear_combination t)
    simp [u.1] at u
  have u := vanish_linear (x:=a) (y:=-b) r₀ (by push_cast;linear_combination t)
  exact ⟨u.1,neg_eq_zero.mp u.2⟩

end Horizon
