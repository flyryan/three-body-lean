module

public import Sill.Band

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
open Tide Reef Foam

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
/-- A nongeneric slope can be recovered by subtraction from the whole
    group. The following lemma treats all other slopes individually. -/
lemma off_axis (p : Spot m X Y L) (c : ∑ i,m i*Z i=0) (o : link m Z Y=0)
    (v : even P) (w : ∀ i j,P i j≠0 → Z j-Z i=r*(X j-X i))
    (h : L.Holds (flow m P Y))
    (t : link m Z X≠ r*link m X X) : link m X (flow m P Y)=0 := by
  have d (i : ι) : flow m P Z i=r*flow m P X i := by
    simp only [flow,mul_sum]
    apply sum_congr rfl
    intro j _
    rcases eq_or_ne (P i j) 0 with l|l
    · simp [l]
    rw [w i j l]
    ring
  have e : link m Z (flow m P Y)=r*link m X (flow m P Y) := by
    rw [Loom.symmetry v m Z Y,Loom.symmetry v m X Y]
    simp only [Loom.link,d,mul_sum]
    apply sum_congr rfl
    intros
    ring
  obtain ⟨r₁,r₂,a⟩ := p.hX.join p.hY h p.base
  have x := expand a m X p.zeroX L.o
  have z := expand a m Z c L.o
  have u : (link m Z X-r*link m X X)*r₁=0 := by
    rw [o,mul_zero,add_zero,e] at z
    rw [p.normal,mul_zero,add_zero] at x
    linear_combination r*x-z
  rw [x,p.normal,(mul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr t)]
  ring

lemma along_axis (p : Spot m X Y L) (v : even P) (e : L.Holds (flow m P Y))
    (w : link m X (flow m P Y)=0) : axial Y (flow m P Y) := by
  obtain ⟨s,d⟩ := p.height_only e w
  have b : Comb X Y (flow m P Y) 0 s := fun i j=>by simpa using d i j
  exact ⟨s,fun i=>by simpa only [stable_mid (Loom.balance v m Y),stable_mid p.zeroY,
    zero_mul,zero_add] using comb_mid p.mass b i⟩


variable (d : Deck m u b L x y z k a)
include d

lemma on_band (o : mixed g) (e : band m u AX Z g r i j≠0) :
    Z j-Z i=r*(AX j-AX i) := by
  by_cases t : tag m u i j=g ∧ slope AX Z i j=r
  · have j := (oblique d (t.1.symm ▸ o)).1
    exact (div_eq_iff (by rw [site,Ridge.diff];exact sub_ne_zero.mpr j)).mp t.2
  exact False.elim (e (by simp [band,cell,t]))

end Sill
