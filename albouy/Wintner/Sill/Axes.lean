module

public import Sill.Lines

@[expose] public section
noncomputable section
namespace Sill
open Set Filter Topology Polynomial

open Four hiding gap
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide hiding link
open Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet Shoal Loom
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {Z T U : ι→ℝ} {i' j' : ι} {P : ι→ι→ℝ}
variable {t' : ℝ}
local notation "AX" => site m u x
local notation "AY" => site m u y
local notation "UX" => angle u x
local notation "UY" => angle u y
variable {s : ℝ}
lemma uneven (e : area L.o L.a L.c X Y ≠ 0) : ∃ i j, Y i ≠ Y j ∧ X i ≠ X j := by
  by_contra! w
  obtain ⟨i,j,n⟩ : ∃ i j, Y i ≠ Y j := by
    by_contra! k
    exact e (by rw [area,k L.a L.o,k L.c L.o]; ring)
  have eq (l : ι) : X l=X i := by
    by_cases f : Y l=Y i
    · exact (w l j (f ▸ n)).trans (w _ _ n).symm
    exact w _ _ f
  exact e (by rw [area,eq L.a,eq L.o,eq L.c]; ring)

lemma Tones.linear (t : Tones m u X (Ridge.level m Y) Z)
    (a : g∈bins m u) (b : mixed g) (r : ℝ) :
    Ridge.Linear Y (actOn m u (line m u X Z g r) Y) := by
  obtain ⟨d,h⟩ := t g a b r
  rw [flow_level,line_eq] at h
  refine ⟨d,fun i j=>?_⟩
  rw [h i,h j,←mul_sub,Ridge.diff]

variable (d : Deck m u b L x y z k a)
include d
lemma radial (q : Quiet m u y) (h : AY i≠AY j) (e : AX i=AX j)
    (l : ι) (f : AY l≠0) : ∃ v, AY l≠AY v ∧ AX l=AX v := by
  have y' : UY j≠UY i := by
    rw [←sub_ne_zero,←Ridge.diff m UY]
    exact sub_ne_zero.mpr h.symm
  have w := which d y'
  unfold site at e
  rw [←Ridge.diff m UX,e,sub_self,abs_zero,zero_div] at w
  obtain ⟨v,o,n⟩ := Ridge.step (overall d q (w ▸ tagged m u i j)) d.mass d.disjoint w h l f
  have h' : AY l≠AY v := by
    intro e
    change AY l*(AY v-AY l)<0 at n
    rw [e,sub_self,mul_zero] at n
    exact (lt_irrefl _ n)
  have o' := (moves d le_rfl (show l≠v from fun e=>h' (congrArg AY e)) o)
  refine ⟨v,h',?_⟩
  rw [eq_comm,←sub_eq_zero,Ridge.diff]
  exact abs_eq_zero.mp ((div_eq_zero_iff.mp o'.2).resolve_right
    (abs_pos.mpr (sub_ne_zero.mpr o'.1)).ne')

lemma chart (q : Quiet m u y) (t : Tones m u AX AY Z) (w : ¬L.Holds Z) :
    ∃ c : ℝ,Ridge.Chart (slide AX Z c) AY AX := by
  obtain ⟨c,h⟩ := Shoal.distinguish (fun i=>(Z i:ℂ)) (fun i=>(AX i:ℂ))
  refine ⟨c,?_,uneven (around d).base,?_,?_,fun {_ _}=>radial d q⟩
  · intro i j e f
    apply distinct_sites d i j _ f
    change Z i+c*AX i=Z j+c*AX j at e
    exact_mod_cast (h i j (by exact_mod_cast e)).2
  · intro r
    by_contra! v
    apply w
    apply (around d).hX.both (around d).hX (p:=r-c) (r:=0)
    intro i j
    have g := v i j
    unfold slide at g
    linear_combination g
  · intro r s i j p l f
    have hs : 0<s := pos_of_mul_pos_left
      (p.rate ▸ (abs_pos.mpr (sub_ne_zero.mpr p.side))) (abs_nonneg _)
    have g := (hit_line d hs).mp p
    have t' := t.linear (g.1 ▸ tagged m u i j) ((angle_mixed d.distinct).mpr hs.ne') (r-c)
    have y' : UY i≠UY j := by
      rw [←sub_ne_zero,←Ridge.diff m UY]
      exact sub_ne_zero.mpr p.height
    obtain ⟨v,h',b⟩ := t'.next line_flip d.mass d.disjoint g y' l f
    exact ⟨v,(hit_line d hs).mpr h',b⟩

end Sill
