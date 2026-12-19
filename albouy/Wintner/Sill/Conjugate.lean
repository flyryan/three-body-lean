module

public import Sill.Split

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
local notation "DX" => skew τ 1 (angle b x)
local notation "DY" => skew τ (-1) (angle b y)
lemma invariant (l : Spot m X Y L) (e : Mirror m X Y Z τ) (v : L.Holds T) :
    L.Holds (T ∘ τ) := by
  obtain ⟨f,g,k⟩ := l.hX.join l.hY v l.base
  apply l.hX.both l.hY (p:=f) (r:= -g)
  intro i j
  rw [Function.comp_apply,Function.comp_apply,k,e.fix,e.fix,e.turn,e.turn]
  ring

lemma reverse (e : Mirror m X Y Z τ) {P : ι→ι→ℝ}
    (q : ∀ i j,P (τ i) (τ j)=P i j) {B D : ι→ι→ℝ}
    (v : ∀ i j,P i j≠0 → D i j=B i j-B (τ i) (τ j)) (i : ι) :
    flow m (diagonal P D) Y i =
      flow m (diagonal P B) Y i+flow m (diagonal P B) Y (τ i) := by
  unfold flow
  rw [←Equiv.sum_comp τ (fun j=>m j * diagonal P B (τ i) j * (Y j-Y (τ i))),←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [diagonal,e.mass,q,e.turn]
  by_cases n : P i j=0
  · rw [n]; ring
  rw [v i j n]
  ring

lemma mirrored (l : Spot m X Y L) (e : Mirror m X Y Z τ) {P : ι→ι→ℝ}
    (q : ∀ i j,P (τ i) (τ j)=P i j) {B D : ι→ι→ℝ}
    (v : ∀ i j,P i j≠0 → D i j=B i j-B (τ i) (τ j))
    (p : L.Holds (flow m (diagonal P B) Y)) : L.Holds (flow m (diagonal P D) Y) := by
  apply p.both (invariant l e p) (p:=1) (r:=1)
  intro i j
  rw [reverse e q v,reverse e q v,Function.comp_apply,Function.comp_apply]
  ring

variable (d : Deck m u b L x y z k a)
include d

lemma masked (l : mixed g) (p : Centre g α) (t : Layered m u x y b g h α J)
    (q : Ridge.Linear UY (rows m u h UY)) (f : ℂ→ℝ) (r : ℝ) :
    L.Holds (flow m (diagonal (band m u AX (rows m u h UX) g r)
      (fun i j=>f (Inlet.mark m u α J i j))) AY) := by
  let R := cell m u AX (rows m u h UX) g r
  have v : respects m u g h α J R := by
    apply cell_respects
    intro i j' i' l' d₁ d₂ _ f
    simpa only [slope,site,Ridge.diff] using read_group d p l d₁ d₂ f q
  have w : respects m u g h α J (fun i j=>R i j*f (Inlet.mark m u α J i j)) := by
    refine ⟨fun i j n=>by simp only [v.1 i j n,zero_mul],?_⟩
    intro i j p q a b c d
    simp only [v.2 i j p q a b c d,c]
  rw [flow_level m _ UY]
  convert t.ruling d w using 2
  funext i j
  exact mul_assoc _ _ _

end Sill
