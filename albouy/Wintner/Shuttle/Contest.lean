module

public import Loom.Newton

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

lemma inside (t : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z) :
    L.Holds (angle (b-b') y) := by
  apply hold p.hX p.hY p.base
  intro σ
  have f := (((d.row_pos x σ).det (d.row_pos y σ)
    (d.row_normal (p.normal_level L.o) t σ))).zero
      (flat_tri (d.flat.mono fun _ r=>r.slice σ) x y z)
      (flat_tri (d.flat'.mono fun _ r=>r.slice σ) x y z)
  have c := congrArg snd f
  rw [couple_det,snd_zero,shared p.tilt σ,p.second_rib,tri_mul₂,diag3,mul_zero,
    zero_add,show ∀ w v : V ps,tri w v 0=0 by simp [tri],add_zero,ribs,ribbon,
    tri_sub₁,tri_mul₁,const_tri,const_tri] at c
  have e := (Horizon.strip c).1
  rw [anti] at e
  rw [cycle]
  exact neg_eq_zero.mp e

end Shuttle
