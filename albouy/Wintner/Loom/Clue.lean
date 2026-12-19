module

public import Loom.Basket

@[expose] public section
noncomputable section
namespace Loom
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

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma clue {q' v' : ℝ→Row ι ℝ} (d : Shadow.Duo m I q v q' v' u b (L.project b))
    (r : resolves m u L x) (h : g∈bins m u) (w : mixed g) :
    L.Holds (flow m (N m u x y g) (angle (L.res b) x)) := by
  have f : angle (b-L.project b) y=0 := funext (p.diffY d.first d.base d.flat r)
  have a := p.rule d p.diffNormal (congrFun f)
  have c (σ : Label→ι) : size σ m u (Shadow.pivot u (b-L.project b))
      (angle u x) (angle u y) g=0 := by
    have v := isolate_odd _ _ 3 (branches d.first) (collect_zero d.first (a σ)) h w
    rw [number,Foam.parallel_size p.first,Foam.parallel_size p.first] at v
    obtain ⟨r,r₁,r₂⟩ := complex_root w
    have e := congrArg (aeval r) v
    rw [map_zero] at e
    exact (Foam.both r₁ r₂ e).1
  have y₀ : basket m u (Shadow.pivot u (b-L.project b)) g (angle u y)=
      flow m (N m u x y g) (angle (L.res b) x) := by
    funext i
    rw [measure p,f]
    simp only [rows,actOn,sliceSum,interaction,Pi.zero_apply,sub_zero,mul_zero,
      ite_self,sum_const_zero,add_zero]
    rfl
  rw [←y₀]
  exact hold p.hX p.hY p.base c

end Loom
