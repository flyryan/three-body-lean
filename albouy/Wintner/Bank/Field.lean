module

public import Bank.Volume

@[expose] public section
noncomputable section
namespace Bank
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
variable {X Y : ι → ℝ} {r : ℝ} {i : ι}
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
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {R : Graph}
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
variable {τ : Equiv.Perm ι}
open Sill
variable {ρ β γ η : ℝ}
variable {E F₀ F₁ F₂ G₀ H₀ : ι→ps} {M : ι→ι→ps}
variable {n₀ n₁ : ℕ}
local notation "op" => Pier.D
local notation "R₀" => Pier.ray
variable {A₁ A₂ B₁ B₂ C₁ : ι→bk}
variable {P₀ B₀ : ι→bk} {j : ι}

def squareR (P B C : ι→bk) (z : V ℝ) (i j : ι) :=
  (P j-P i)^2+(B j-B i)^2+bc (pc (z ⬝ᵥ z)⁻¹)*(bx*(C j-C i))^2

structure Field (m : ι→ℝ) (u b : Row ι ℝ) (x y z : V ℝ) (k a : ℝ)
    (P B C : ι→bk) (K : ι→ι→bk) : Prop where
  xlaw : ∀ i,SpeedLaw 0 (P i) (pull m K P i)
  ylaw : ∀ i,SpeedLaw 0 (B i) (pull m K B i)
  zlaw : ∀ i,SpeedLaw 1 (C i) (pull m K C i)
  x0 : Wave (site m u x) (layer P 0) (R₀ a)
  y0 : Wave (site m u y) (layer B 0) (R₀ k)
  z0 : Wave (site m u y) (layer C 0) 1
  x1 : ∀ i,atₚ 0 (layer P 1 i)=angle b x i
  y1 : ∀ i,atₚ 0 (layer B 1 i)=angle b y i
  frac : ∀ i j, j≠i → squareR P B C z i j*(K i j)^2=1
  diag : ∀ i,K i i=0
  start : ∀ i j,atₑ 0 (K i j)=pc (len (u j-u i))⁻¹ * invr (tag m u i j)
  plane : ∀ Z, (∑ i,m i*Z i=0) → Constraint m (site m u x) (site m u y) Z P B C

lemma physics (d : Deck m u b L x y z k a) (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ᶠ t in atTop,leanOn (q t)) :
    ∃ P₀ B₀ C K,Field m u b x y z k a P₀ B₀ C K := by
  obtain ⟨Q,W,K,j⟩ := from_escape s
  have w := d.uniform' L.o
  obtain ⟨C,D,c⟩ := from_normal s l w
  refine ⟨column Q x,column Q y,C,K, (motion s j · x), (motion s j · y), north s l j w c,
    flatX s j d,flatY s j d,flatZ s l d w c,(center1 l j · x),(center1 l j · y),?_,
    j.diagonal,j.initialK s,fun _ p => surface d e p j c⟩
  intro i h r
  rw [squareR,←metric d j c]
  exact j.radii s i h r

end Bank
