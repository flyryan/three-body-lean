module

public import Bank.Response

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
variable {f₁ f₂ f₃ : ps} {ν₁ ν₂ : Profile→ℝ}
variable {r₀ : Profile→ps}
variable {r₁ r₂ : ℝ}
local notation "TY" => (Z+β • AY)

lemma end_case (d : Left m u b L x y z k a) (l : Field m u b x y z k a P₀ B₀ C K)
    (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η)
    (h : Stray AX TY (layer P₀ 1) f) (v : Split AX AY (layer B₀ 1) (pc γ) w)
    (c : Wave AY (layer C 1) f₁) (w₁ : Rate m u AX ν₁) (w₂ : Rate m u AY ν₂)
    (u₀ : ∀ g∈bins m u,flow m (Loom.N m u x y g) Z=0) (p : ∀ g ∈ bins m u, BranchOK g) :
    γ=0 ∧ β=0 := by
  obtain ⟨u₁,hx⟩ := density d.deck l h v w₁ w₂ u₀
  have i₁ : Inside AX AY (drive m (kernelR K 1) (liftR AY)) := by
    rw [hx]
    exact from_base _ _ _ _
  obtain ⟨i₂,i₃⟩ := two_planes l w₁ w₂ i₁ v c
  obtain ⟨e,d₀⟩ := get_match d l o h v c i₂ i₃
  subst γ
  refine ⟨rfl,?_⟩
  by_contra q
  rw [map_zero] at v
  have u₂ := pressure l (around d.deck) o.drift w₁ w₂ i₁ l.y0 v.alone l.z0 c i₂ i₃ d₀
  have u₃ := detected (around d.deck) hx Z
  have u₄ := responds d l h v.alone o.drift i₂ u₀ q
  obtain ⟨g,j,t,m₁,m₂⟩ := visible d o w₁
  exact q (Pier.limit _ _ _ _ β a p j t m₁ m₂ u₃ u₄ u₂)

theorem alignment (d : Left m u b L x y z k a)
    (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ᶠ t in atTop,leanOn (q t)) :
    ∃ Z ρ η,Offset m AX AY Z (angle b x) (angle b y) ρ 0 0 η := by
  obtain ⟨P,B,C,K,h⟩ := physics d.deck s l e
  obtain ⟨Z,ρ,β,γ,η,o⟩ := Bank.offset (around d.deck) d.inside (angle b x)
  obtain ⟨ν₁,ν₂,w₁,w₂⟩ := rates d
  obtain ⟨f,p⟩ := leadX h o w₁
  obtain ⟨w,t⟩ := leadY h o w₂
  obtain ⟨f₁,r⟩ := vertical_step h w₂
  have z₀ := fun g j=>Bank.cancel d s l e o (g:=g) j
  obtain ⟨rfl,rfl⟩ := end_case d h o p t r w₁ w₂ z₀ (branches s)
  exact ⟨Z,ρ,η,o⟩

end Bank
