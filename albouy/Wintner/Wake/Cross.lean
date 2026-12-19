module

public import Wake.Rows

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


namespace Deck
variable (p : Deck m u b L x y z k a)
include p

lemma twice (t : Foam.Visit m I q v u b g)
    (w : h∈bins m u) (d : mixed h) :
    L.Holds (rows m u h (rows m u g (angle u y))) := by
  have r := fun σ=> Foam.cross_size t p.first p.rate p.flat p.tilt σ w d
  rw [←action]
  exact extract (hold p.hX p.hY p.base (fun σ=>(r σ).1))
    (hold p.hX p.hY p.base (fun σ=>(r σ).2)) (p.offset_ne w d) (p.effect _ _)

lemma horizontal (t : Foam.Visit m I q v u b g) (j : g∈bins m u)
    (w : ¬Linear (angle u y) (rows m u g (angle u y))) :
    resolves m u L x := by
  have v := p.vertical t.first t.base t.flat
  obtain ⟨l,d,f⟩ := p.hX.join p.hY (v g j t.test.mix) p.base
  have n : l≠0 := by
    rintro rfl
    apply w
    exact ⟨d,fun i k=>by simpa using f i k⟩
  intro h m₀ h₀
  apply extract (a:=1) (b:=-d) (p.twice t m₀ h₀) (v h m₀ h₀) n
  intro i
  rw [one_mul,neg_mul,←sub_eq_add_neg,sub_eq_iff_eq_add]
  exact actOn_linear f (oneBin m u h) m u i

lemma locked (t : Foam.Visit m I q v u b g) (j : g∈bins m u)
    (w : ¬Linear (angle u y) (rows m u g (angle u y))) (e : L.res W=0) :
    L.res (force m W)=0 := p.closed (p.horizontal t j w) (p.vertical t.first t.base t.flat) e

end Deck

end Wake
