module

public import Shuttle.Contest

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

lemma weighted_extra {R : Type} [CommRing R] (x y a p q r u w b v : V R) (s : R) :
    Horizon.weighted 0 x (s • y+b) y a y 0 p q r u (r+s • w+v) w =
      4*tri a y r + tri x y w + tri a b w - tri a y v := by
  have tri_zero₃ (d e : V R) : tri d e 0=0 := by rw [cycle,cycle,tri_zero]
  simp only [Horizon.weighted,tri_add₂,tri_mul₂,diag3,zero_mul,mul_zero,tri_zero₃,
    add_zero]
  rw [anti a r y,anti a w y,anti a v y]
  ring

lemma extra_watch (x f a y r w R W e j : V ps)
    (h : 4*tri (couple a 0) (couple y 0) (couple r R)+
      tri (couple x f) (couple y 0) (couple w W) +
      tri (couple a 0) (couple 0 e) (couple w W) -
      tri (couple a 0) (couple y 0) (couple 0 j) = 0) :
    4*tri a y R + tri f y w + tri x y W+tri a e w-tri a y j=0 := by
  have c := congrArg snd h
  simpa only [snd_add,snd_sub,DualNumber.snd_mul,snd_zero,couple_det,tri_zero,
    show ∀ u v : V ps, tri u 0 v=0 by simp [tri],mul_zero,zero_add,
    zero_mul,add_zero,show fst (4:dp)=4 by exact fst_natCast 4,
    show snd (4:dp)=0 by exact snd_natCast 4,add_assoc] using c

end Shuttle
