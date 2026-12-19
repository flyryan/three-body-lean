module

public import Bank.Radicals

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

def bump (a k : ℝ) (X Y : ι→ℝ) (E F : ι→ps) (i j : ι) : ps :=
  R₀ a*pc (X j-X i)*(E j-E i)+R₀ k*pc (Y j-Y i)*(F j-F i)

def curve2 (a k : ℝ) (z : V ℝ) (X Y : ι→ℝ) (P B : ι→bk) (i j : ι) : ps :=
  2*R₀ a*pc (X j-X i)*(layer P 2 j-layer P 2 i)+(layer P 1 j-layer P 1 i)^2+
  (2*R₀ k*pc (Y j-Y i)*(layer B 2 j-layer B 2 i)+(layer B 1 j-layer B 1 i)^2)+
  pc (z ⬝ᵥ z)⁻¹*(pc (Y j-Y i))^2

variable (l : Field m u b x y z k a P₀ B₀ C K)
include l

lemma square₁ (i j : ι) : atₑ 1 (squareR P₀ B₀ C z i j)=
    2*bump a k AX AY (layer P₀ 1) (layer B₀ 1) i j := by
  simp only [squareR,map_add,square1,PowerSeries.coeff_C_mul,(shift_sq _).1,
    mul_zero,add_zero,map_sub]
  change 2*(layer P₀ 0 j-layer P₀ 0 i)*(layer P₀ 1 j-layer P₀ 1 i)+
    2*(layer B₀ 0 j-layer B₀ 0 i)*(layer B₀ 1 j-layer B₀ 1 i)=_
  rw [l.x0 j i,l.y0 j i,bump]
  ring

lemma square₂ (i j : ι) : atₑ 2 (squareR P₀ B₀ C z i j)=curve2 a k z AX AY P₀ B₀ i j := by
  simp only [squareR,map_add,square2,PowerSeries.coeff_C_mul,(shift_sq _).2,map_sub]
  simp only [curve2,layer]
  have c := l.z0 j i
  have p := l.x0 j i
  have h := l.y0 j i
  simp only [layer] at c p h
  rw [c,p,h]
  ring

lemma kernel₁ (i j : ι) :
    kernelR K 1 i j= -3*bump a k AX AY (layer P₀ 1) (layer B₀ 1) i j*
      (pc (len (u j-u i))⁻¹ * invr (tag m u i j))^5 := by
  rcases eq_or_ne j i with rfl|t
  · simp [kernelR,l.diag,bump]
  rw [kernelR,cube1 (l.frac i j t) (square₁ l i j),l.start]

lemma kernel₂ (i j : ι) :
    2*kernelR K 2 i j= -3*curve2 a k z AX AY P₀ B₀ i j*
      (pc (len (u j-u i))⁻¹ * invr (tag m u i j))^5+
      15*(bump a k AX AY (layer P₀ 1) (layer B₀ 1) i j)^2*
      (pc (len (u j-u i))⁻¹ * invr (tag m u i j))^7 := by
  rcases eq_or_ne j i with rfl|t
  · simp [kernelR,l.diag,bump,curve2]
  rw [kernelR,cube2 (l.frac i j t) (square₁ l i j),l.start,square₂ l]

end Bank
