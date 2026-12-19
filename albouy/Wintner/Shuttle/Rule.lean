module

public import Shuttle.Parts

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

lemma relation (t : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z) (σ : Label→ι) :
    4*watch σ (angle u x) (angle u y) (surge m u (b-b')) (angle u y)+
      watch σ (angle (b-b') x) (angle u y) (inferred m u) (angle u y)+
      watch σ (angle u x) (angle u y) (surgeRate m u (b-b')) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (surgeRate m u (b-b')) (angle u y)+
      watch σ (angle u x) (angle (b-b') y) (inferred m u) (angle u y)-
      watch σ (angle u x) (angle u y) (inferred m u) (angle (b-b') y)=0 := by
  obtain ⟨J,K,L,H⟩ := d.constraint x y (p.normal_level (σ 0)) t σ
  rw [shared p.tilt σ,p.change_plane,p.change_plane,cut_sum,part_sheet _ _ _ (col (angle (b-b') y)),
    cut_sum,half,p.turn,Shadow.projected,
    add_right_comm,add_comm (_ • _) (couple _ _),p.second_rib,
    couple_add (_ • _) _,couple_constant] at H
  rw [weighted_extra] at H
  have z := extra_watch _ _ _ _ _ _ _ _ _ _ H
  rw [ribs,ribbon,tri_sub₁,tri_mul₁] at z
  unfold watch
  linear_combination z

end Shuttle
