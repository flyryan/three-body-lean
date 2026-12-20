module

public import Moor.System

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
open Quay
variable {U V:Mat} {Z:Path} {x y:ℝ}
variable (d:Station U V Z A B C₀ E F x a b)
include d

theorem shifted (r:Bent U Z f g) (m:Moves U V) (h:Erased (tide Z) n) :
    Shift n A B C₀ (row (impulse Z) n) (row (slope Z f g) n)
      (row (tide Z) n) (row (twist V Z) n) := by
  obtain ⟨i₁,i₂⟩:=repel d r.pair h
  obtain ⟨K,q,_⟩:=d.balance r m (Moor.head d.momentum)
  have b:All (slope Z f g):=q.all
  obtain ⟨u,v⟩:=peak d r i₁ b
  refine ⟨rays d.r₁ d.r₂ d.r₃,?_,i₂,v⟩
  have e:∀ᶠ s in atTop,Quay.coeff U V Z (bend Z f g) s*slope Z f g s=
      3*(radial Z s-front U Z s)*impulse Z s-(tide Z s-twist V Z s) := by
    filter_upwards [r.balance m,eventually_gt_atTop (0:ℝ)] with s y t
    unfold slope impulse;field_simp at y
    linear_combination -y
  have w:All (impulse Z):=d.momentum
  have j:=((Brine.fixed 3).mul (d.inner.sub d.outer))
  have i:=row_left u b (d.block r) e
  rw [row_sub (j.mul (Moor.head w)).all (d.binary.sub d.group).all,
    row_sub d.binary.all d.group.all,i₁.lower w j.all,row_base j,map_ofNat] at i
  have z : 2*pc (1/2)=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg pc (show (2:ℝ)*(1/2)=1 by norm_num)
  unfold Jetty.first Jetty.gap
  linear_combination -2*i - A^2*row (slope Z f g) n*z

omit d in
lemma equalPower {β:ps} (u:δ A=B*A+β) (c:cc A=0) : cc β=0:=by
  have w:=congrArg cc u
  rw [Reed.cc_δ,map_add,map_mul,c,mul_zero,zero_add] at w
  exact w.symm

end Moor
