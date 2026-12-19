module

public import Bank.Layers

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

lemma unit (l : F*H^2=1) : atₑ 0 F*(atₑ 0 H)^2=1 := by
  have p := congrArg (atₑ 0) l
  simp only [sq,prod0] at p ⊢
  simpa using p

lemma branch1 (l : F*H^2=1) (r : atₑ 1 F=2*f) :
    atₑ 1 H= -f*(atₑ 0 H)^3 := by
  have p := congrArg (atₑ 1) l
  have s : atₑ 1 (1:bk)=0 := by simp
  simp only [sq,prod1,prod0,s,r] at p
  apply mul_left_cancel₀ (show (2:ps)≠0 by
    rw [←map_ofNat (PowerSeries.C (R:=ℝ))]
    exact (map_ne_zero_iff _ PowerSeries.C_injective).mpr (by norm_num))
  linear_combination atₑ 0 H*p-2*atₑ 1 H*unit l

lemma cube1 (l : F*H^2=1) (r : atₑ 1 F=2*f) :
    atₑ 1 (H^3)= -3*f*(atₑ 0 H)^5 := by
  rw [show H^3=H*H*H by ring,prod1,prod0,prod1,branch1 l r]
  ring

lemma branch2 (l : F*H^2=1) (r : atₑ 1 F=2*f) :
    2*atₑ 2 H= -atₑ 2 F*(atₑ 0 H)^3+3*f^2*(atₑ 0 H)^5 := by
  have p := congrArg (atₑ 2) l
  have s : atₑ 2 (1:bk)=0 := by simp
  simp only [sq,prod2,prod1,prod0,s,r,branch1 l r] at p
  linear_combination atₑ 0 H*p-(2*atₑ 2 H+f^2*(atₑ 0 H)^5)*unit l

lemma cube2 (l : F*H^2=1) (r : atₑ 1 F=2*f) :
    2*atₑ 2 (H^3)= -3*atₑ 2 F*(atₑ 0 H)^5+15*f^2*(atₑ 0 H)^7 := by
  rw [show H^3=H*H*H by ring,prod2,prod0,prod1,prod2,branch1 l r]
  linear_combination 3*(atₑ 0 H)^2*branch2 l r

lemma square1 (U : bk) : atₑ 1 (U^2)=2*atₑ 0 U*atₑ 1 U := by rw [sq,prod1];ring

lemma square2 (U : bk) : atₑ 2 (U^2)=2*atₑ 0 U*atₑ 2 U+(atₑ 1 U)^2 := by
  rw [sq,prod2]
  ring

lemma shift_sq (U : bk) : atₑ 1 ((bx*U)^2)=0 ∧ atₑ 2 ((bx*U)^2)=(atₑ 0 U)^2 := by
  simp [square1,square2]

end Bank
