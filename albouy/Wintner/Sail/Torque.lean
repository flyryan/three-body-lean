module

public import Sail.Combine

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

lemma torque (m : ι → ℝ) (u : Row ι ℝ) (x y : V ℝ) (p r : ℝ) :
    ∑ i, m i*((angle u x i-p)*angle (force m u) y i-
      (angle u y i-r)*angle (force m u) x i)=0 := by
  rw [←image,←image]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
  let f (i j : ι) := m i*((angle u x i-p)*interaction m u (angle u y) i j-
    (angle u y i-r)*interaction m u (angle u x) i j)
  have e (i j : ι) : f i j= - f j i := by
    simp only [f,interaction]
    rw [len_sub (u i) (u j)]
    ring
  change ∑ i,∑ j,f i j=0
  have w : ∑ i,∑ j,f i j= -(∑ i,∑ j,f i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>e j i
  linarith

lemma find_center (h : c≠0) (a R S : ℝ) :
    ∃ p r : ℝ, R= -a*p+c*r ∧ S= -c*p-a*r := by
  obtain ⟨p,r,j,k⟩ := span_two (h:=R) (h':=S) (x:= -a) (y:=c) (x':= -c)
    (y':= -a) (by nlinarith [sq_nonneg a,sq_pos_of_ne_zero h])
  exact ⟨p,r,by linear_combination j,by linear_combination k⟩

lemma constant (m : ι → ℝ) (hm : ∀ i,0<m i) {p r : ℝ}
    (h : ∑ i,m i*((X i-p)^2+(Y i-r)^2)=0) (i : ι) : X i=p ∧ Y i=r := by
  have l (j : ι) (_ : j∈Finset.univ) :
      0≤m j*((X j-p)^2+(Y j-r)^2) := mul_nonneg (hm j).le (by positivity)
  have a := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg l).mp h i
    (Finset.mem_univ i))).resolve_left (hm i).ne'
  constructor <;> nlinarith [sq_nonneg (X i-p),sq_nonneg (Y i-r)]

end Sail
