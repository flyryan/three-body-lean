module

public import Wake.Read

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

lemma assess {q' v' : ℝ→Row ι ℝ} (d : Duo m I q v q' v' u b (L.project b))
    (h : g∈bins m u) (w : mixed g) (v₀ : ¬ Linear (angle u y) (rows m u g (angle u y)))
    (r : resolves m u L x) : L.Holds (angle (L.res b) x) := by
  have f := p.vertical d.first d.base d.flat
  obtain ⟨a,d₀,u₀⟩ := p.hX.join p.hY (f g h w) p.base
  have a₀ : a≠0 := by
    rintro rfl
    exact v₀ ⟨d₀,fun i j=>by simpa using u₀ i j⟩
  apply hold p.hX p.hY p.base
  intro σ
  have t := p.indication d h w p.diffNormal (p.diffY d.first d.base d.flat r) σ
  change tri (cut σ (rows m u g (angle u y))) (cut σ (angle (L.res b) x))
    (cut σ (angle u y))=0 at t
  rw [u₀.read,tri_add₁,tri_mul₁,tri_mul₁,diag2,mul_zero,add_zero,anti1] at t
  exact neg_eq_zero.mp ((mul_eq_zero.mp t).resolve_left a₀)

lemma recovered (t : Foam.Visit m I q v u b g) (h : g∈bins m u)
    (w : ¬Linear (angle u y) (rows m u g (angle u y))) : L.res b=0 := by
  have r := p.horizontal t h w
  obtain ⟨_,_,_,d⟩ := p.companion t.first t.base t.flat r
  have e := p.assess d h t.test.mix w r
  have l : L.res (L.res b)=L.res b := by
    change L.res (b-L.project b)=_
    rw [map_sub,L.closed,sub_zero]
  funext i
  have h₁ : angle (L.res b) x i=0 := by
    change L.res b i ⬝ᵥ x=0
    simpa only [←L.drop,l] using e i
  rw [p.resolved t.first t.base t.flat r i,h₁,zero_smul]
  rfl

theorem affine (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (h : g∈bins m u) (w : mixed g)
    (j : ¬Linear (angle u y) (rows m u g (angle u y))) :
    Chords.LocalAffine I q := by
  have t : Foam.Visit m I q v u b g := ⟨s,l,e,w,branches s g h⟩
  exact confined s (Oar.cell s l p.fit (fun _=>p.locked t h j) (p.recovered t h j))

end Deck

end Wake
