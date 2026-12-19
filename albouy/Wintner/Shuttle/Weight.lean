module

public import Shuttle.Rule

@[expose] public section
noncomputable section
namespace Shuttle
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

open Loom
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ}

def angleError (σ : Label→ι) (m : ι→ℝ) (u b : Row ι ℝ) (x y : V ℝ) (g : Profile) :=
    Sail.trace σ m u (angle b x) (angle u y) (angle u y) g +
    Sail.trace σ m u (angle u x) (angle b y) (angle u y) g -
    Sail.trace σ m u (angle u x) (angle u y) (angle b y) g

def weight (σ : Label→ι) (m : ι→ℝ) (u b : Row ι ℝ) (x y : V ℝ) (g : Profile) :=
  atom (size σ m u (Shadow.pivot u b) (angle u x) (angle u y) g)
    (size σ m u (Shadow.pivot u b) (angle (force m u) x) (angle u y) g)
    (size σ m u (Shadow.pivot (force m u) b) (angle u x) (angle u y) g)
    (size σ m u (Shadow.pivot (force m u) b) (angle (force m u) x) (angle u y) g)
    (angleError σ m u b x y g) g


lemma total (s : Separate m I q v u) (w :
    4*watch σ (angle u x) (angle u y) (surge m u b) (angle u y)+
      watch σ (angle b x) (angle u y) (inferred m u) (angle u y)+
      watch σ (angle u x) (angle u y) (surgeRate m u b) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (surgeRate m u b) (angle u y)+
      watch σ (angle u x) (angle b y) (inferred m u) (angle u y)-
      watch σ (angle u x) (angle u y) (inferred m u) (angle b y)=0) :
    ∑ g∈bins m u,(weight σ m u b x y g : ps)*invr g^7=0 := by
  simp only [inspect_rise,inspect_rate,read_gather,read_watch] at w
  have h : (-3:ps)≠0 := by
    intro z
    have t : pc (-(3:ℝ))=pc 0 := by rw [map_neg,map_ofNat,map_zero];exact z
    have u := PowerSeries.C_injective t
    norm_num at u
  apply mul_left_cancel₀ h
  rw [mul_zero]
  refine Eq.trans ?_ w
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro g j
  rw [weight,angleError,inscribe (branches s g j)]
  simp only [Shadow.branch,thread,blend,map_sub,map_add]
  ring

end Shuttle
