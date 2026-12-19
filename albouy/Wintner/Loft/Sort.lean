module

public import Loft.Edge

@[expose] public section
noncomputable section
namespace Loft
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam Pier
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

variable {P B N R S : Block} {β γ : ℝ} {f : ℝ → ℝ}

variable (d : Start P B N a k β γ) (e : Drift B N R S γ)

variable {c x y z h : ℝ}

variable {m : Dot} {u v : ℝ → ℝ}
variable (r : Ready m a k F) (j : Head (size m (x^2)) (poly g))

open Finset
variable {ι : Type} [Fintype ι] {i : ι} {t : ι→Profile}
  {s : Finset Profile} {p l : Profile → ℝ} {X Y Z W : ι→ℝ}

def strip (t : ι→Profile) (w : ι→ℝ) (g : Profile) :=
  ∑ i, if t i=g then w i else 0

lemma sort {A : Type} [CommRing A] (C : ℝ →+* A) (w : ι→ℝ) (v : Profile→A)
    (h : ∀ i,t i ∈ s) :
    ∑ i, C (w i)*v (t i)=∑ g∈s,C (strip t w g)*v g := by
  simp only [strip,map_sum,sum_mul]
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (t i) (h i),ite_eq_left rfl]
  intro q _ a
  rw [ite_eq_right (Ne.symm a),map_zero,zero_mul]

lemma clean (w : ι→ℝ) (v : Profile→ℝ)
    (h : ∀ i,t i ∈ s) (c : ∀ g∈s,strip t w g = 0) :
    ∑ i,w i*v (t i) = 0 := by
  refine (sort (RingHom.id ℝ) w v h).trans (sum_eq_zero (fun g d=>?_))
  rw [c g d,map_zero,zero_mul]

structure Assign (m : Dot) (X W : ι→ℝ) (s : Finset Profile)
    (l : Profile→ℝ) (t : ι→Profile) : Prop where
  belongs : ∀ i, t i ∈ s
  through : ∀ i, W i≠0 → X i^2=l (t i)
  root : ∀ i, W i≠0 → Head (size m (X i^2)) (poly (t i))

def feed (m : Dot) (W X Y Z : ι→ℝ) (w : ℝ) :=
  ∑ i, piece m (W i) (X i) (Y i) (Z i) w

def total (t : ι→Profile) (W X : ι→ℝ) := strip t (fun i=>W i*X i)

end Loft
