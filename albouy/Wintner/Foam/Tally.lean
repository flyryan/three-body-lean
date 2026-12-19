module

public import Foam.Rule

@[expose] public section
noncomputable section
namespace Foam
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
variable {L : Grid ι} {k a : ℝ}

def tally (σ : Label→ι) (m : ι→ℝ) (u b : Row ι ℝ) (x y : V ℝ) (g : Profile) :=
  atom (size σ m u (pivot u b) (angle u x) (angle u y) g)
    (size σ m u (pivot u b) (angle (force m u) x) (angle u y) g)
    (size σ m u (pivot (force m u) b) (angle u x) (angle u y) g)
    (size σ m u (pivot (force m u) b) (angle (force m u) x) (angle u y) g)
    (Sail.trace σ m u (angle b x) (angle u y) (angle u y) g +
      Sail.trace σ m u (angle u x) (angle b y) (angle u y) g -
      Sail.trace σ m u (angle u x) (angle u y) (angle b y) g) g

lemma total (s : Separate m I q v u)
    (w : 4*watch σ (angle u x) (angle u y) (surge m u b) (angle u y)+
      watch σ (angle b x) (angle u y) (inferred m u) (angle u y)+
      watch σ (angle u x) (angle u y) (surgeRate m u b) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (surgeRate m u b) (angle u y)+
      watch σ (angle u x) (angle b y) (inferred m u) (angle u y)-
      watch σ (angle u x) (angle u y) (inferred m u) (angle b y)=0) :
    ∑ g∈bins m u,(tally σ m u b x y g : ps)*invr g^7=0 := by
  rw [inspect_rise,inspect_rate,inspect_rate,read_gather,read_watch,read_watch,read_watch] at w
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
  rw [tally,inscribe (branches s g j)]
  simp only [branch,thread,blend,map_add,map_sub]
  ring


namespace Visit

variable (d : Visit m I q v u b g)
include d

lemma single (c : Comb (angle u x) (angle u y) (angle (force m u) y) 0 k)
    (e : ∀ i j, (u i-u j) ⬝ᵥ z=0) (t : aligned u b y z)
    (σ : Label→ι) {h : Profile} (j : h∈bins m u) {v₀ : ℂ} (w : v₀.im≠0)
    (o : aeval v₀ (Horizon.curve h)=0) :
    aeval v₀ (tally σ m u (dye m u g) x y h)=0 :=
  isolate (f:=tally σ m u (dye m u g) x y) (branches d.first) (by decide : 0<7)
    (total d.first (d.rule c e t σ)) j w o

end Visit

end Foam
