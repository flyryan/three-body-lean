module

public import Cove.Leg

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
lemma moment_of_weight (d:e.Good) (r:e.r=f.r)
    (n:e.weight*e.a+f.weight*f.a=0):Moment e f:=by
  unfold Edge.weight at n
  rw [←r] at n
  have p:=d.length
  field_simp at n
  unfold Moment
  linarith

lemma sum_zero (n:Moment e f) (i:e.r=f.r) (l:e.path=f.path)
    (x:Stretch j u 0 e) (y:Stretch j u 0 f):T₀ e+T₀ f=0:=by
  unfold Moment at n
  have h:=congrArg pc n
  simp only [map_add,map_mul,map_zero] at h
  simp only [T₀,ripple,beta,along,side,x.shift,x.side,y.shift,y.side,i,l,zero_mul,
    add_zero,Reed.line_scale]
  linear_combination 3*(pc f.r⁻¹*invr f.path)^5*line 1 u*line 1 j*h

lemma second (z:Safe e) :
    cc (T₂ a b γ e) =
    (a^3+b^3)*cc γ^2/(2*e.r^9)*(35*(e.m*e.a^3*e.b)-15*e.r^2*(e.m*e.a*e.b)):=by
  simp only [T₂,plume,map_mul,map_neg,map_add,map_pow,map_ofNat,PowerSeries.constantCoeff_C,
    inv_one z,along,side,Reed.cc_line]
  by_cases r:e.r=0
  · simp [r]
  field_simp
  ring

lemma skew (z:Safe e) (w:Safe f) (d:e.Good) (l:e.r=f.r)
    (r:cc γ≠0) (m:0<a) (k:0<b)
    (n:Moment e f) (h:cc (T₂ a b γ e+T₂ a b γ f)=0):Skew e f:=by
  have y:=d.length
  have p:0<(a^3+b^3)*cc γ^2/(2*e.r^9):=by positivity
  rw [map_add,second z,second w,←l,←mul_add] at h
  have j:=(mul_eq_zero.mp h).resolve_left p.ne'
  unfold Moment at n
  unfold Skew
  linear_combination j/35+3*e.r^2*n/7

end Cove
