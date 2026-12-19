module

public import Horizon.Seventh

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

def core (m : Label → ℝ) (u : Row Label ℝ) (x y : V ℝ) (A : Kernel ℝ) (g : Profile) : ℝ :=
  tri x y (act (piece m u A g) y)

def kernelTest (m : Label → ℝ) (u : Row Label ℝ) (x y f : V ℝ) (A B : Kernel ℝ) (g : Profile) :
    ℝ[X] := upper (core m u x y A g) (core m u f y A g)
      (core m u x y B g) (core m u f y B g) g

def silent (m : Label → ℝ) (u : Row Label ℝ) (x y f : V ℝ) (A B : Kernel ℝ) :=
    4*tri (constV x) (constV y) (act (peak m u A B) (constV y))+
    tri (ribbon x f) (constV y) (act (peakRate m u A B) (constV y))=0

set_option maxHeartbeats 600000 in
lemma silence_kills {f : V ℝ} (safe : ∀ g∈catalog m u,Branch g (denom g) (invr g))
    (h : silent m u x y f A B) (a : g∈catalog m u) {v : ℂ}
    (n : v.im≠0) (r : aeval v (curve g)=0) :
    aeval v (kernelTest m u x y f A B g)=0 := by
  refine isolate (f:=kernelTest m u x y f A B) safe (by decide : 0<7) ?_ a n r
  rw [silent,ribbon,tri_sub₁,tri_mul₁] at h
  simp only [peak,peakRate,act_sub,act_kernel,
    tri_sub₃,tri_mul₃,tune_det] at h
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib] at h
  unfold kernelTest
  simp_rw [core]
  rw [Finset.sum_congr rfl (fun g hg =>
    upper_head (safe g hg) (tri x y (act (piece m u A g) y)) (tri f y (act (piece m u A g) y))
      (tri x y (act (piece m u B g) y)) (tri f y (act (piece m u B g) y)))]
  exact h

end Horizon
