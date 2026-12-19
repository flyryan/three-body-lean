module

public import Horizon.Groups

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

def numerator (a b : ℝ) (g : Profile) : ℝ[X] :=
  C (4*a) * curve g - C 3 * tangent g * (C a-X*C b)

lemma numerator_kill {a b : ℝ} {g : Profile} {z : ℂ} (r : z.im≠0)
    (q : aeval z (curve g)=0) (p : aeval z (numerator a b g)=0) :
    a=0 ∧ b=0 := by
  rw [numerator,map_sub,map_mul,q,mul_zero,zero_sub,neg_eq_zero,map_mul,map_mul] at p
  have h : aeval z (C (3:ℝ)) * aeval z (tangent g) ≠0 :=
    mul_ne_zero (by simp) (tangent_ne r g)
  have e := (mul_eq_zero.mp p).resolve_left h
  rw [map_sub,aeval_C,map_mul,aeval_X,aeval_C,algR,algR] at e
  have b := vanish_linear (x:=a) (y:=-b) r (by push_cast;linear_combination e)
  exact ⟨b.1,neg_eq_zero.mp b.2⟩

lemma fifth {g : Profile} (d : Branch g (denom g) (invr g)) :
    poly g * invr g^5=invr g^3 := by
  rw [←d.square,show (5:ℕ)=2+3 by decide,pow_add,←mul_assoc,←mul_pow,d.inverse]
  simp

def blend (g : Profile) : ps := -3*first g*invr g^5

lemma form_head {g : Profile} (d : Branch g (denom g) (invr g)) (a b : ℝ) :
    (numerator a b g : ps)*invr g^5 =
    4*(invr g^3*pc a)+(blend g*pc a-px*(blend g*pc b)) := by
  simp only [numerator,coe_sub,coe_mul,coe_C,coe_X,curve_series,tangent_series]
  simp only [map_mul,map_ofNat,blend]
  linear_combination 4*pc a*(fifth d)

lemma inferred_eq (m : Label → ℝ) (u : Row Label ℝ) :
    inferred m u=collection m u blend := by
  ext i j
  simp only [inferred,collection,blend]
  ring

end Horizon
