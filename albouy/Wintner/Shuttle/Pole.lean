module

public import Shuttle.Weight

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

variable (p : Wake.Deck m u b L x y z k a)
include p

variable (d : Shadow.Duo m I q v q' v' u b b')
include d

lemma readings (t : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z) (h : g∈bins m u)
    (w : mixed g) (σ : Label→ι) :
    angleError σ m u (b-b') x y g=0 ∧
    size σ m u (Shadow.pivot u (b-b')) (angle u x) (angle u y) g=0 := by
  have v := isolate_odd _ _ 3 (branches d.first) (total d.first (relation p d t σ)) h w
  rw [weight,Foam.parallel_size p.first,Foam.parallel_size p.first] at v
  obtain ⟨r,r₁,r₂⟩ := complex_root w
  have e := congrArg (aeval r) v
  rw [map_zero] at e
  exact ⟨signal w v,(Foam.both r₁ r₂ e).1⟩

end Shuttle
