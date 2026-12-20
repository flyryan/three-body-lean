module

public import Cove.Platform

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
open Reed
def Weight (A:ps) (j:ℝ) := dc A=j*cc A

namespace Weight
lemma prod (x:Weight A j) (y:Weight B k) : Weight (A*B) (j+k):=by
  rw [Weight,dc_mul,map_mul,x,y];ring
lemma mul (x:Weight A j) (y:Weight B k) (p:j+k=h) : Weight (A*B) h:=p ▸ x.prod y

lemma constant (a:ℝ) : Weight (pc a) 0:=by rw [Weight,dc_C,zero_mul]
lemma scale (x:Weight A j) (a:ℝ) : Weight (pc a*A) j:=(constant a).mul x (zero_add _)
lemma coeff (x:Weight A j) {n:ℕ} : Weight (n*A) j:=by
  simpa using x.scale (n:ℝ)
lemma opposite (x:Weight A j) : Weight (-A) j:=by rw [Weight,map_neg,map_neg,x,mul_neg]
lemma add (x:Weight A j) (y:Weight B j) : Weight (A+B) j:=by
  rw [Weight,map_add,map_add,x,y,mul_add]
lemma sub (x:Weight A j) (y:Weight B j) : Weight (A-B) j:=by
  rw [Weight,map_sub,map_sub,x,y,mul_sub]
lemma power (x:Weight A j) (n:ℕ) : Weight (A^n) (n*j):=by
  induction n with
  | zero=>simpa using constant 1
  | succ n e=>rw [pow_succ]; exact e.mul x (by push_cast;ring)
lemma left (x:Weight (A*B) h) (y:Weight A j) (z:cc A≠0) (p:j+k=h) : Weight B k:=by
  rw [Weight]
  apply mul_left_cancel₀ z
  rw [Weight,dc_mul,y,map_mul,←p] at x
  linear_combination x
lemma linear (a:ℝ) : Weight (Jetty.line 1 a) a:=by
  simp [Weight, Jetty.line]
lemma adjust (x:Weight A j) (p:j=k) : Weight A k:=p ▸ x
end Weight

end Cove
