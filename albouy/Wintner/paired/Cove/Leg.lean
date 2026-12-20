module

public import Cove.Root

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
def Mirror (e f:Edge) := e.m=f.m ∧ ((e.a=f.a ∧ e.b= -f.b) ∨ (e.a= -f.a ∧ e.b=f.b))
def Room (S:ℝ) (e f:Edge) := (f.a-e.a)^2+(f.b-e.b)^2=S^2
def Moment (e f:Edge) := e.m*e.a*e.b+f.m*f.a*f.b=0
def Skew (e f:Edge) := e.m*e.a^3*e.b+f.m*f.a^3*f.b=0

lemma distinct (d:e.Good) (r:f.Good) (s:e.r=f.r) (l:Room e.r e f)
    (x:e.a*f.b-e.b*f.a≠0) (n:Moment e f):
    e.a≠0 ∧ e.b≠0:=by
  have p:=d.size
  have q:=r.size
  rw [←s] at q
  have g:=d.length
  have w:=r.mass
  unfold Room at l
  unfold Moment at n
  constructor
  · intro a
    have y:f.a≠0:=fun h=>x (by rw [h,a];ring)
    rw [a,mul_zero,zero_mul,zero_add] at n
    have z:=(mul_eq_zero.mp n).resolve_left (mul_ne_zero w.ne' y)
    rw [a,z] at l
    rw [a] at p
    rw [z] at q
    nlinarith
  intro b
  have y:f.b≠0:=fun h=>x (by rw [h,b];ring)
  rw [b,mul_zero,zero_add] at n
  have z:=(mul_eq_zero.mp ((mul_eq_zero.mp n).resolve_right y)).resolve_left w.ne'
  rw [b,z] at l
  rw [b] at p
  rw [z] at q
  nlinarith

lemma incidence (d:e.Good) (r:f.Good) (s:e.r=f.r) (l:Room e.r e f)
    (x:e.a*f.b-e.b*f.a≠0) (n:Moment e f) (z:Skew e f) : Mirror e f:=by
  obtain ⟨u,v⟩:=distinct d r s l x n
  unfold Moment at n
  unfold Skew at z
  have p:e.a^2=f.a^2:=by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero d.mass.ne' u) v)
    linear_combination z-f.a^2*n
  have q:e.b^2=f.b^2:=by
    have y:=d.size
    rw [s,p] at y
    linarith [r.size]
  have a:e.a*e.b= -f.a*f.b:=by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp p with h|h <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with g|g <;>
      rw [h,g]
    · exact (x (by rw [h,g];ring)).elim
    · ring
    exact (x (by rw [h,g];ring)).elim
  refine ⟨?_,?_⟩
  · apply mul_right_cancel₀ (mul_ne_zero u v)
    linear_combination n-f.m*a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp p with h|h
  · exact .inl ⟨h,(mul_left_cancel₀ u <|by rw [a,h];ring)⟩
  exact .inr ⟨h,(mul_left_cancel₀ u <|by rw [a,h])⟩

end Cove
