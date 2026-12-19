module

public import Sill.Fold
public import Sill.Base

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
def pickPart (α : ℂ) (a k c : ℝ) (w : ℂ) :=
  (w.im+k*(α.im*w.re-α.re*w.im))/((k-a)*α.im*c)

lemma separate (h : a≠k) (p : α.im≠0) (n : c≠0) (d₀ : ℝ)
    (e : A-B=(1-α*a)*(↑c*↑r)+(1-α*k)*(↑d₀*↑s)) :
    pickPart α a k c A-pickPart α a k c B=r := by
  unfold pickPart
  rw [←sub_div,div_eq_iff (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.symm) p) n)]
  have e₁ := congrArg Complex.re e
  have e₂ := congrArg Complex.im e
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.one_re,
    Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.one_im] at e₁ e₂
  linear_combination k*α.im*e₁+(1-k*α.re)*e₂

variable (d : Deck m u b L x y z k a) (e : Mirror m (site m u x) (site m u y) Z τ)
include d e

lemma skew_mark (l : mixed g) (n : tag m u i j=g) (f : Layered m u x y b g h α J) :
    Inlet.mark m u α J i j - Inlet.mark m u α J (τ i) (τ j) =
      (1-α*a)*(↑(1-portionY a k g)*↑(slope AX DX i j)) +
      (1-α*k)*(↑(portionY a k g)*↑(slope AY DY i j)) := by
  rw [marker d l n,marker d l ((tags d e i j).trans n)]
  have x₀ (i j : ι) : UX (τ i)-UX (τ j)=1*(UX i-UX j) := by
    rw [←Ridge.diff m UX,←Ridge.diff m UX,one_mul]
    exact congrArg₂ (·-·) (e.fix i) (e.fix j)
  have y₀ (i j : ι) : UY (τ i)-UY (τ j)=(-1)*(UY i-UY j) := by
    rw [←Ridge.diff m UY,←Ridge.diff m UY]
    change AY (τ i)-AY (τ j)=(-1)*(AY i-AY j)
    rw [e.turn,e.turn];ring
  have hx := folded_ratio f.1 one_ne_zero x₀
    (fun g i=>by rw [plus d e,one_mul]) (by norm_num) i j
  have hy := folded_ratio f.2.1 (by norm_num) y₀
    (fun g i=>by rw [minus d e,neg_one_mul]) (by norm_num) i j
  have f₁ : slope AX DX i j=slope UX DX i j := by rw [slope,slope,Ridge.diff]
  have f₂ : slope AY DY i j=slope UY DY i j := by rw [slope,slope,Ridge.diff]
  rw [f₁,f₂,←hx,←hy]
  ring

end Sill
