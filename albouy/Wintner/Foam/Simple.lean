module

public import Foam.Echo
public import Horizon.Place

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
variable {i j : Profile} {a b f g w : ps}
local notation "χ" => (algebraMap ℝ ℂ)

lemma first_order {z : ℂ} (x : mixed i) (n : z.im≠0)
    (e : aeval z (curve i)=0) :
    rootMultiplicity z ((curve i).map χ) = 1 := by
  let r : ℂ[X] := C ((i.2:ℝ):ℂ)*X + C (2*(i.1:ℂ) + i.2*z)
  have j : ¬ r.IsRoot z := by
    intro h
    simp only [IsRoot,r,eval_add,eval_mul,eval_C,eval_X] at h
    have u : (i.1:ℂ)+(i.2:ℂ)*z=0 := by linear_combination h/2
    have v := (vanish_linear n u).2
    exact ((sq_nonneg i.1).trans_lt x).ne' v
  have l : (curve i).map χ=(X-C z)*r := by
    simp only [curve,_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_one,
      _root_.map_ofNat,aeval_X,aeval_C,algR] at e
    have c := congrArg (C (R:=ℂ)) e
    simp only [_root_.map_add,_root_.map_mul,_root_.map_one,_root_.map_pow,
      _root_.map_ofNat,_root_.map_zero] at c
    simp only [curve,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_ofNat,Polynomial.map_X,Polynomial.map_pow,algR,r,
      _root_.map_add,_root_.map_mul,_root_.map_ofNat]
    linear_combination c
  have m : r≠0 := by intro t;apply j;rw [IsRoot,t,eval_zero]
  rw [l,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) m),
    rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero j,add_zero]

lemma odd_root {p q r : ℝ[X]} (x : mixed i) (n : p≠0) (v : r≠0)
    {z : ℂ} (y : z.im≠0) (e : aeval z (curve i)=0)
    (u : q≠0) (b : aeval z r≠0)
    (eq : p*p*curve i=q*q*r) : False := by
  have a : p.map χ ≠0 := Polynomial.map_ne_zero n
  have d : q.map χ ≠0 := Polynomial.map_ne_zero u
  have c : (curve i).map χ ≠0 := by
    intro k
    have w := first_order x y e
    rw [k, rootMultiplicity_zero] at w
    exact Nat.zero_ne_one w
  have f : r.map χ≠0 := Polynomial.map_ne_zero v
  have l : ¬(r.map χ).IsRoot z := by rwa [IsRoot,eval_map_algebraMap]
  have h := congrArg (fun w => rootMultiplicity z (Polynomial.map χ w)) eq
  simp only [Polynomial.map_mul] at h
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero a a) c),
    rootMultiplicity_mul (mul_ne_zero a a),first_order x y e,
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero d d) f),
    rootMultiplicity_mul (mul_ne_zero d d),rootMultiplicity_eq_zero l] at h
  omega

end Foam
