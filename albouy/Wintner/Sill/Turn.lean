module

public import Sill.Match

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
variable {τ : Equiv.Perm ι}
lemma folded (r s : ℝ) : signature a 0 0 k r (-s)=signature a 0 0 k r s := by
  unfold signature
  congr 1 <;> ring

variable (d : Deck m u b L x y z k a) (e : Mirror m (site m u x) (site m u y) Z τ)
include d e

lemma tags (i j : ι) : tag m u (τ i) (τ j)=tag m u i j := by
  rw [d.classify,d.classify,←Ridge.diff m UX,←Ridge.diff m UY,
    ←Ridge.diff m UX,←Ridge.diff m UY]
  change signature a 0 0 k (AX (τ j)-AX (τ i)) (AY (τ j)-AY (τ i))=_
  rw [e.fix,e.fix,e.turn,e.turn,show -AY j- -AY i= -(AY j-AY i) by ring,folded]

lemma stones (i j : ι) : stone u (τ i) (τ j)=stone u i j := by
  rw [stone,stone,len,len,(d.norms (τ i) (τ j)).1,(d.norms i j).1,
    ←Ridge.diff m UX,←Ridge.diff m UY,←Ridge.diff m UX,←Ridge.diff m UY]
  have h : (AX (τ j)-AX (τ i))^2+(AY (τ j)-AY (τ i))^2 =
      (AX j-AX i)^2+(AY j-AY i)^2 := by rw [e.fix,e.fix,e.turn,e.turn]; ring
  unfold site at h
  rw [h]

lemma bands (g : Profile) (r : ℝ) (i j : ι) :
    band m u AX Z g r (τ i) (τ j)=band m u AX Z g r i j := by
  simp only [band,cell,stones d e,tags d e,slope,e.keep,e.fix]
  rfl

lemma turns {X : ι→ℝ} {c : ℝ}
    (f : ∀ i j, X (τ i)-X (τ j)=c*(X i-X j)) (g : Profile) (i : ι) :
    rows m u g X (τ i)=c*rows m u g X i := by
  rw [←Loom.piece,flow,flow,←Equiv.sum_comp τ,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [f,e.mass,stripe,stripe,stones d e,tags d e]
  ring

lemma plus (g : Profile) (i : ι) : rows m u g UX (τ i)=rows m u g UX i := by
  have f (i j : ι) : UX (τ i)-UX (τ j)=1*(UX i-UX j) := by
    rw [←Ridge.diff m UX,←Ridge.diff m UX,one_mul]
    exact congrArg₂ (·-·) (e.fix i) (e.fix j)
  simpa only [one_mul] using turns d e f g i

lemma minus (g : Profile) (i : ι) : rows m u g UY (τ i)= -(rows m u g UY i) := by
  have f (i j : ι) : UY (τ i)-UY (τ j)=(-1)*(UY i-UY j) := by
    rw [←Ridge.diff m UY,←Ridge.diff m UY]
    change AY (τ i)-AY (τ j)=(-1)*(AY i-AY j)
    rw [e.turn,e.turn]; ring
  simpa only [neg_one_mul] using turns d e f g i

end Sill
