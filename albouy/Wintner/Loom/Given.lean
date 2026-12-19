module

public import Loom.Shape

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

lemma speed_x (i : ι) : flow m (stone u) (site m u x) i=a*site m u x i := by
  have d := comb_mid p.mass p.first i
  rw [←total,stable_mid (balance (stone_even u) m _),zero_mul,add_zero] at d
  exact d

lemma speed_y (i : ι) : flow m (stone u) (site m u y) i=k*site m u y i := by
  have d := comb_mid p.mass p.rate i
  rw [←total,stable_mid (balance (stone_even u) m _),zero_mul,zero_add] at d
  exact d

lemma around : Spot m (site m u x) (site m u y) L := by
  refine ⟨p.mass,center_fit m p.hX,center_fit m p.hY,?_,at_mean p.mass _ L.o,
    at_mean p.mass _ L.o,orthogonal (stone_even u) (speed_x p) (speed_y p) p.distinct⟩
  simp only [area,site,diff]
  exact p.base

lemma distinct_sites (i j : ι) (e : site m u x i=site m u x j) (f : site m u y i=site m u y j) :
    i=j := by
  by_contra h
  have z := dot_pos (sub_ne_zero.mpr (p.disjoint i j h))
  have d := (p.norms j i).1
  unfold site at e f
  rw [←sub_eq_zero,diff] at e f
  rw [d,e,f] at z
  norm_num at z

lemma across (r : ℝ) : ¬∀ i j,site m u x i-site m u x j=r*(site m u y i-site m u y j) := by
  intro e
  apply (around p).base
  rw [area,e,e]
  ring

end Loom
