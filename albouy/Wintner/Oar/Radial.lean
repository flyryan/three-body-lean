module

public import Oar.Roots
public import Oar.Reduction

@[expose] public section
noncomputable section
namespace Oar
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}

namespace Mode

variable (p : Mode m u b L x y z k a c)
include p


local notation "Y₀" => angle u y
local notation "X₀" => angle u x
local notation "Z₀" => offset m u x k

lemma equalZ (h : tag m u i j=rootTag k) : Z₀ j-Z₀ i=0 := by
  obtain ⟨_,_,t⟩ := p.coordinate p.pitch.disjoint i j
  rw [h,show width k (rootTag k)=0 by simp only [rootTag,width];ring,zero_mul] at t
  exact sq_eq_zero_iff.mp t.symm

lemma radial_tag (h : Z₀ j-Z₀ i=0) (e : j≠i) : tag m u i j=rootTag k := by
  obtain ⟨_,s,t⟩ := p.coordinate p.pitch.disjoint i j
  have w := pow_pos (len_pos (sub_ne_zero.mpr (p.pitch.disjoint j i e))) 2
  rw [h,mul_zero] at s
  rw [h,zero_pow (by decide)] at t
  have f := (mul_eq_zero.mp s).resolve_right w.ne'
  have l := (mul_eq_zero.mp t).resolve_right w.ne'
  dsimp only [spine,width] at f l
  refine Prod.ext (show (tag m u i j).1= -k by linarith) ?_
  change (tag m u i j).2=k^2
  linear_combination l+2*k*f

lemma radial_direction (h : tag m u i j=rootTag k) :
    X₀ j-X₀ i=(c/(k-a))*(Y₀ j-Y₀ i) ∧
    angle (force m u) x j-angle (force m u) x i=k*(X₀ j-X₀ i) := by
  have w := p.expression i j
  rw [p.equalZ h] at w
  constructor
  · field_simp [sub_ne_zero.mpr p.unequal.symm]
    linear_combination w
  linear_combination p.accel j i - w

lemma nonhorizontal (h : Y₀ i≠Y₀ j) :
    mixed (tag m u i j) ∨ tag m u i j=rootTag k := by
  by_cases e : Z₀ j-Z₀ i=0
  · exact Or.inr (p.radial_tag e (fun t=>h (congrArg Y₀ t.symm)))
  left
  rw [p.split p.pitch.disjoint]
  refine ⟨?_,(sub_ne_zero.mp e).symm⟩
  rwa [←sub_ne_zero,tall,diff,sub_ne_zero]

lemma horizontal_edge (e : mixed (tag m u i j) ∨ tag m u i j=rootTag k)
    (w : Y₀ i=Y₀ j) : u i=u j := by
  have l := p.metric i j
  rcases e with e|e
  · have g := ((p.split p.pitch.disjoint i j).mp e).1
    rw [←sub_ne_zero,tall,diff,w,sub_self] at g
    contradiction
  by_contra k
  have g := pow_pos (len_pos (sub_ne_zero.mpr (Ne.symm k))) 2
  rw [l,(p.radial_direction e).1,w,sub_self,mul_zero] at g
  norm_num at g

end Mode

end Oar
