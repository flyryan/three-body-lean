module

public import Wake.Odd

@[expose] public section
noncomputable section
namespace Wake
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


lemma signal {t u e : ℝ} (c : mixed g) (p : atom t (a*t) u (a*u) e g=0) : e=0 := by
  obtain ⟨r,r₁,r₂⟩ := complex_root c
  obtain ⟨rfl,rfl⟩ := Foam.both (a:=a) (d:=t) (f:=u) (e:=e) r₁ r₂ (by rw [p,map_zero])
  have h := congrArg (eval (0:ℝ)) p
  simpa [atom,upper,Horizon.curve,tangent] using h

variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ}

namespace Deck
variable (p : Deck m u b L x y z k a)
include p
lemma second_rib (σ : Label→ι) :
    cut σ (shifted m u y)=(1-px*pc k) • constV (cut σ (angle u y)) := by
  rw [ribs,p.rate.read]
  simp only [zero_smul,zero_add,ribbon_multiple]

lemma normal_level (o i : ι) : u i ⬝ᵥ z=u o ⬝ᵥ z :=
  sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (p.flat i o))

lemma turn (σ : Label→ι) (P H : ι→ι→ps) :
    cut σ (sheet (board P H) (duoCol (shifted m u y) 0)) =
    dual (1-px*pc k) 0 • couple (cut σ (sheet P (col (angle u y))))
      (cut σ (sheet H (col (angle u y)))) := by
  rw [projected]
  simp only [varied p.rate,map_zero,mul_zero,sub_zero,zero_smul,zero_add,cut_scale,
    couple_mul]

lemma change_plane (σ : Label→ι) (P H : ι→ι→ps) :
    cut σ (sheet (board P H) (duoCol (col (angle b z)) 0)) =
    couple (cut σ (sheet P (col (angle u y)))) (cut σ (sheet H (col (angle u y)))) := by
  rw [projected,shared_sheet p.tilt,shared_sheet p.tilt]


variable (d : Duo m I q v q' v' u b b')
include d

lemma rule (g : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z) (f : ∀ i,angle (b-b') y i=0) (σ : Label→ι) :
    4*watch σ (angle u x) (angle u y) (surge m u (b-b')) (angle u y)+
      watch σ (angle (b-b') x) (angle u y) (inferred m u) (angle u y)+
      watch σ (angle u x) (angle u y) (surgeRate m u (b-b')) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (surgeRate m u (b-b')) (angle u y)=0 := by
  have h : angle (b-b') y=0 := funext f
  have c : col (0:ι→ℝ)=0 := funext fun _=>map_zero _
  obtain ⟨J,K,L,H⟩ := d.constraint x y (normal_level p (σ 0)) g σ
  rw [h,clip_zero,show constV 0=0 by funext i; simp [constV],c,shared p.tilt σ,change_plane p,change_plane p,cut_sum,
    turn p,projected,add_comm _ (couple _ _),second_rib p,couple_constant] at H
  rw [weighted_restrict] at H
  have j := dual_watch _ _ _ _ _ _ _ _ H
  rw [ribs,ribbon,tri_sub₁,tri_mul₁] at j
  unfold watch
  linear_combination j



lemma indication (j : g∈bins m u) (h : mixed g)
    (r : ∀ i, b' i ⬝ᵥ z=b i ⬝ᵥ z) (l : ∀ i,angle (b-b') y i=0) (σ : Label→ι) :
    Sail.trace σ m u (angle (b-b') x) (angle u y) (angle u y) g=0 := by
  have y := isolate_odd _ _ 3 (branches d.first)
    (collect_zero d.first (p.rule d r l σ)) j h
  rw [number,Foam.parallel_size p.first,Foam.parallel_size p.first] at y
  exact signal h y

end Deck

end Wake
