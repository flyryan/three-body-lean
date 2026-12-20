module

public import Moor.Leading

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
namespace Shift
variable (v:Shift n A B C₀ P Q T H) (r:Ray A (2/3) a) (s:Ray B 1 b) (u:Ray C₀ 1 c)
include v r s u

lemma rigidity (e:0<n) (y:H=0) : T=0:=by
  subst H
  have z (k:ℕ):coef k P=0 ∧ coef k Q=0 ∧ coef k T=0:=by
    induction k using Nat.strong_induction_on with
    | ind k ih=>
      have w:=v.low r s u (k:=k) (fun i h=>(ih i h).1) (fun i h=>(ih i h).2.1)
      rw [map_zero] at w
      exact w.zero (by positivity)
  ext k
  rw [(z k).2.2,map_zero]

lemma bottom : Low n (cc P) (cc Q) (cc T) (cc H):=by
  simpa using v.low r s u (blank _) (blank _)

end Shift

structure Response (n h j l p q x y z w:ℝ) : Prop where
  first : (n+5)*x= -4*h*p-3*z
  next : (n+8)*y=3*x-6*(2*h/3-l)*q
  shear : 6*(j-2*h/3)*p-2*x =
    (2*(j+l-4*h/3)+8*h/9)*q-10/9*y+2*(z-w)

lemma Shift.response (v:Shift n A B C₀ P Q T H) (r:Ray A (2/3) a)
    (s:Ray B 1 b) (u:Ray C₀ 1 c) :
    Response n a b c (cc P) (cc Q) (dc P) (dc Q) (dc T) (dc H):=by
  obtain ⟨a₁,a₂⟩:=Reed.ray_coeff r
  obtain ⟨b₁,b₂⟩:=Reed.ray_coeff s
  obtain ⟨c₁,c₂⟩:=Reed.ray_coeff u
  constructor
  · have e:=congrArg dc v.power
    rw [Reed.dc_δ,map_add,Reed.dc_mul,map_add,Reed.dc_C,map_sub,two_mul,Reed.dc_two,
      map_add,zero_sub,zero_add,a₂,map_add,PowerSeries.constantCoeff_C,
      map_sub,Reed.cc_two,map_add,a₁] at e
    linarith
  · have e:=congrArg dc v.angle
    rw [Reed.dc_δ,map_sub,Reed.dc_mul,map_add,Reed.dc_C,map_add,two_mul,map_add,
      map_sub,c₂,a₂,map_add,PowerSeries.constantCoeff_C,map_add,map_add,
      PowerSeries.coeff_one,map_one,map_sub,c₁,a₁] at e
    norm_num at e
    linarith
  have e:=congrArg dc v.line
  simp only [Jetty.gap,Jetty.first,Reed.dc_mul,Reed.dc_square,map_mul,map_sub,map_add,
    map_pow,Reed.cc_six,Reed.dc_six,Reed.dc_two,Reed.cc_two,a₁,b₁,c₁,a₂,b₂,c₂] at e
  linarith

end Moor
