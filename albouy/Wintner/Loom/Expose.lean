module

public import Loom.Basket
public import Loom.Key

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

lemma dot_free (t : Quiet m u y) (w : g∈bins m u) (r : mixed g) :
    link m (site m u y) (rows m u g (angle u x))=0 := by
  have l := mixed_axial p t w r
  have e := l.link_mul m (site m u x) (around p).normal
  have a := symmetry (stripe_even m u g) m (site m u y) (site m u x)
  simp only [site,flow_level,piece] at a
  exact a.trans e

lemma projected (t : Quiet m u y) (e : Foam.Visit m I q v u b g) (w : g∈bins m u)
    (j : h∈bins m u) (r : mixed h) :
    L.Holds (flow m (N m u x y h) (rows m u g (angle u x))) := by
  have first := fun σ=> Foam.cross_size e p.first p.rate p.flat p.tilt σ j r
  have H := hold p.hX p.hY p.base (fun σ=>(first σ).1)
  have u₁ := fit_y p t h j r
  obtain ⟨l,d⟩ := mixed_axial p t w e.test.mix
  apply Wake.extract (a:=1) (b:=-portionY a k h*l) H u₁ one_ne_zero
  intro i
  rw [one_mul,one_mul,measure p,action,action]
  have z : rows m u h (rows m u g (angle u y)) i=l*rows m u h (angle u y) i := by
    have b : Comb (angle u y) (angle u y) (rows m u g (angle u y)) l 0 := by
      intro i j
      rw [d,d,←mul_sub,site,diff,zero_mul,add_zero]
    simpa only [rows,zero_mul,add_zero] using actOn_linear b (oneBin m u h) m u i
  rw [z];ring

end Loom
