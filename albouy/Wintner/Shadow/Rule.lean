module

public import Shadow.Compound
public import Shadow.Orbit
public import Shadow.Intercept

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

lemma dual_watch (x f a y r w R W : V ps)
    (h : 4*tri (couple a 0) (couple y 0) (couple r R)+
      tri (couple x f) (couple y 0) (couple w W)=0) :
    4*tri a y R + tri f y w + tri x y W=0 := by
  rw [add_assoc]
  have e := congrArg snd h
  simpa only [snd_add,DualNumber.snd_mul,snd_zero,couple_det,tri_zero,
    show ∀ u v : V ps, tri u 0 v=0 by simp [tri],mul_zero,zero_add,
    zero_mul,add_zero,show fst (4:dp)=4 by exact fst_natCast 4,
    show snd (4:dp)=0 by exact snd_natCast 4] using e

open Ridge
variable (p : Crown.Frame m u b x y z k) (d : Duo m I q v q' v' u b b')
include p d

lemma rule (g : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z) (f : ∀ i,angle (b-b') y i=0) (σ : Label→ι) :
    4*watch σ (angle u x) (angle u y) (surge m u (b-b')) (angle u y)+
      watch σ (angle (b-b') x) (angle u y) (inferred m u) (angle u y)+
      watch σ (angle u x) (angle u y) (surgeRate m u (b-b')) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (surgeRate m u (b-b')) (angle u y)=0 := by
  have h : angle (b-b') y=0 := funext f
  have c : col (0:ι→ℝ)=0 := funext fun _=>map_zero _
  obtain ⟨J,K,L,H⟩ := d.constraint x y (normal_level p (σ 0)) g σ
  rw [h,clip_zero,show constV 0=0 by funext i; simp [constV],c,shared p.tilt σ,change_plane p,change_plane p,cut_sum,
    curve p,projected,add_comm _ (couple _ _),second_rib p,couple_constant] at H
  rw [weighted_restrict] at H
  have j := dual_watch _ _ _ _ _ _ _ _ H
  rw [ribs,ribbon,tri_sub₁,tri_mul₁] at j
  unfold watch
  linear_combination j

end Shadow
