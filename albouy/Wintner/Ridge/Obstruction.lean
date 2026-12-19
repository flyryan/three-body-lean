module

public import Ridge.Skew

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

namespace Oriented
variable (p : Oriented m u b x y z k)
include p

lemma chart (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) :
    Chart (angle u x) (tall m u y) (offset m u x k) := by
  obtain ⟨σ,t⟩ := p.independent
  have q := s.away
  refine ⟨p.unique q,direction t,p.free,?_,?_⟩
  · intro r w i j h a l'
    have A := p.linear s l e (tagged m u i j)
      ((p.split q i j).mpr ⟨h.height,h.side⟩)
    obtain ⟨b',k,z⟩ := step A s.run.mass q (i:=i) (j:=j) rfl h.height a l'
    exact ⟨b',p.transfer q h k,z⟩
  intro i j d g a l'
  have v : straightBin m u i j := fun g₁ => ((p.split q i j).mp g₁).2 g
  have n : angle u y i≠angle u y j := by
    rw [←sub_ne_zero,←diff m]
    exact sub_ne_zero.mpr d
  obtain ⟨d',u',f⟩ := (p.remaining s l e).next (sym' m u) s.run.mass q v n a l'
  have l₂ : tall m u y a≠tall m u y d' := by
    intro h
    change tall m u y a*(tall m u y d'-tall m u y a)<0 at f
    rw [h,sub_self,mul_zero] at f
    exact lt_irrefl _ f
  refine ⟨d',l₂,?_⟩
  exact by_contra fun j=>u' ((p.split q a d').mpr ⟨l₂,j⟩)

theorem obstruction (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (h : ∀ i,tall m u y i≠0) :
    Fintype.card ι≤4 :=
  (p.chart s l e).four h

end Oriented

end Ridge
