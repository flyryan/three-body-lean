module

public import Sill.Marker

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
def cell (m : ι→ℝ) (u : Row ι ℝ) (X Z : ι→ℝ) (g : Profile) (r : ℝ) (i j : ι) : ℝ :=
  if tag m u i j=g ∧ slope X Z i j=r then 1 else 0

def band (m : ι→ℝ) (u : Row ι ℝ) (X Z : ι→ℝ) (g : Profile) (r : ℝ) (i j : ι) :=
  stone u i j * cell m u X Z g r i j

lemma band_even (m : ι→ℝ) (u : Row ι ℝ) (X Z : ι→ℝ) (g : Profile) (r : ℝ) :
    even (band m u X Z g r) := by
  intro i j
  simp only [band,cell,stone_even u i j,Ridge.tag_flip m u i j,slope_flip X Z i j]

def Bands (m : ι→ℝ) (u : Row ι ℝ) (X Y Z : ι→ℝ) (L : Grid ι) :=
  ∀ g∈bins m u, mixed g → ∀ r, L.Holds (flow m (band m u X Z g r) Y)

def Tones (m : ι→ℝ) (u : Row ι ℝ) (X Y Z : ι→ℝ) :=
  ∀ g∈bins m u, mixed g → ∀ r, axial Y (flow m (band m u X Z g r) Y)

lemma cell_respects (w : ∀ i j p q,tag m u i j=g → tag m u p q=g →
    Inlet.mark m u α J i j=Inlet.mark m u α J p q →
    Inlet.mark m u α (Inlet.embed (dye m u h)) i j=Inlet.mark m u α (Inlet.embed (dye m u h)) p q →
    slope X Z i j=slope X Z p q) (r : ℝ) : respects m u g h α J (cell m u X Z g r) := by
  constructor
  · intro i j l
    simp [cell,l]
  intro i j p q u v a b
  simp [cell,u,v,w i j p q u v a b]


variable (d : Deck m u b L x y z k a)
include d

lemma frequency (s : Separate m I q v u) (o : Gives m q u b) (t : ∀ᶠ t in atTop,leanOn (q t))
    (l : mixed g) (w : g∈bins m u) (j : mixed h) (e : h∈bins m u) :
    ∃ α J, Centre g α ∧ Layered m u x y b g h α J := by
  obtain ⟨α,v,f⟩ := complex_root l
  have p : Centre g α := ⟨v,f⟩
  obtain ⟨J,h⟩ := layered s o t d p (branches s g w) (h:=h) ⟨j,branches s h e⟩
  exact ⟨α,J,p,h⟩

lemma split_by_force (s : Separate m I q v u) (o : Gives m q u b)
    (t : ∀ᶠ t in atTop,leanOn (q t)) (q' : Quiet m u y) (j : mixed h) (e : h∈bins m u) :
    Bands m u AX AY (rows m u h UX) L := by
  intro g w l r
  obtain ⟨α,J,p,f⟩ := frequency d s o t l w j e
  rw [flow_level m _ UY]
  apply f.ruling d (cell_respects _ _)
  intro i j' i' l' d₁ d₂ _ f
  simpa only [slope,site,Ridge.diff] using read_group d p l d₁ d₂ f (q' _ e j)

end Sill
