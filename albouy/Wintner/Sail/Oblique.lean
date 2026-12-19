module

public import Sail.Slope

@[expose] public section
noncomputable section
namespace Sail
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

omit [Fintype ι] in
lemma base_area (f : L.Holds X) (g : L.Holds Y) {o : ι} (e : area o i j X Y≠0) :
    area L.o L.a L.c X Y≠0 := by
  intro a
  apply e
  rw [area,f.diff i o,g.diff j o,f.diff j o,g.diff i o]
  unfold area at a
  linear_combination ((L.p i-L.p o)*(L.r j-L.r o)-(L.p j-L.p o)*(L.r i-L.r o))*a

lemma transverse (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (v : ¬Straight u)
    (c : coordinates x y z) (n : ∀ i j,(u i-u j) ⬝ᵥ z=0) (a : aligned u b y z)
    {o : ι} (w : area o i j (angle u y) (angle (force m u) y)≠0) :
    ∃ a b₁ c d,Pitch m u (frame w) x y z a b₁ c d := by
  have k (σ : Label → ι) := ribbon_zero (leading s l h n σ x y)
  have X : (frame w).Holds (angle u x) := by
    rw [Beam.fit]
    intro r
    have z := (k (pick o i j r)).2.1
    rw [a.read,diag3,zero_add,anti,slice,slice,slice] at z
    exact neg_eq_zero.mp z
  have A : (frame w).Holds (angle (force m u) x) := by
    rw [Beam.fit]
    intro r
    have z := (k (pick o i j r)).2.2
    rw [a.read,anti,slice,slice,slice] at z
    exact neg_eq_zero.mp z
  obtain ⟨Y,B⟩ := own w
  obtain ⟨a,b,z₀⟩ := pivot v c n o
  have k := base_area X Y z₀
  obtain ⟨_,_,r⟩ := X.join Y A k
  obtain ⟨t,_,p⟩ := X.join Y B k
  refine ⟨_,_,_,_,s.run.mass,s.away,c,n,X,Y,k,r,p,?_⟩
  intro e
  apply w
  rw [area,p j o,p i o,e]
  ring

theorem affinity (s : Separate m I q v u) (h : ∀ᶠ t in atTop,leanOn (q t))
    (n : ¬Straight u) (k : test m u q) : Chords.LocalAffine I q := by
  obtain ⟨b,l⟩ := s.constant
  obtain ⟨x,y,z,c,p,a,o,i,j,w⟩ := select s l h n ((alternative l).mp k)
  obtain ⟨_,_,_,_,d⟩ := transverse s l h n c p a w
  exact confined s (d.affine s l h a)

end Sail
