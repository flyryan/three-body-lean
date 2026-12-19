module

public import Sill.Oblique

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
omit [Fintype ι] in
lemma unit_scale {X : ι→ℝ} {U : ι→ℂ} {a r : ℝ} (h : X j≠X i)
    (l : (X j-X i)^2 = r * a) (e : a≠0) :
    (↑(X j-X i):ℂ)*(U j-U i)/a= r*quotient X U i j := by
  rw [quotient,←mul_div_assoc,div_eq_div_iff (Complex.ofReal_ne_zero.mpr e)
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))]
  have p := congrArg Complex.ofReal l
  rw [Complex.ofReal_pow,Complex.ofReal_mul] at p
  linear_combination (U j-U i)*p

lemma left {α : ℂ} (p : α.im≠0) (a : ℝ) : 1-α*a≠0 := by
  intro h
  have e := sub_eq_zero.mp h
  have j := congrArg Complex.im e
  simp [p] at j
  simp [j] at e


variable (d : Deck m u b L x y z k a)
include d

lemma marker (l : mixed g) (e : tag m u i j=g) (J : Row ι ℂ) :
    Inlet.mark m u α J i j =
      (1-α*a)*(↑(1-portionY a k g)*quotient (angle u x) (tint J x) i j) +
      (1-α*k)*(↑(portionY a k g)*quotient (angle u y) (tint J y) i j) := by
  subst g
  have z := oblique d l
  have t : j≠i := by rintro rfl;exact z.1 rfl
  have r : len (u j-u i)^2≠0 := by
    rw [len_sq]
    exact (dot_pos (sub_ne_zero.mpr (d.disjoint j i t))).ne'
  rw [Inlet.mark,measure d,show size2 u i j=len (u j-u i)^2 from (len_sq _).symm,
    add_div,mul_assoc,mul_assoc,mul_div_assoc (1-α*a),mul_div_assoc (1-α*k),
    unit_scale (U:=tint J x) z.1 (sizeX d i j) r,unit_scale (U:=tint J y) z.2 (sizeY d i j) r]

lemma mark_identifies (p : Centre g α) (l : mixed g) (u₁ : tag m u i j=g)
    (u₂ : tag m u i' j'=g) (v : Inlet.mark m u α J i j=Inlet.mark m u α J i' j')
    (b : quotient (angle u y) (tint J y) i j = quotient (angle u y) (tint J y) i' j') :
    quotient (angle u x) (tint J x) i j = quotient (angle u x) (tint J x) i' j' := by
  rw [marker d l u₁,marker d l u₂,b] at v
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (nontrivial d l u₁).1)
    (mul_left_cancel₀ (left p.im a) (add_right_cancel v))

lemma read_group (p : Centre g α) (l : mixed g) (u₁ : tag m u i j=g)
    (u₂ : tag m u i' j'=g)
    (v : Inlet.mark m u α (Inlet.embed (dye m u h)) i j =
      Inlet.mark m u α (Inlet.embed (dye m u h)) i' j')
    (q : Ridge.Linear (angle u y) (rows m u h (angle u y))) :
    slope (angle u x) (rows m u h (angle u x)) i j =
      slope (angle u x) (rows m u h (angle u x)) i' j' := by
  have y₀ := (oblique d (u₁.symm ▸ l)).2
  have z := (oblique d (u₂.symm ▸ l)).2
  have w : quotient (angle u y) (tint (Inlet.embed (dye m u h)) y) i j =
      quotient (angle u y) (tint (Inlet.embed (dye m u h)) y) i' j' := by
    obtain ⟨c,t⟩ := q
    rw [quotient_embed,quotient_embed,Wake.action,slope,slope,t,t,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr y₀),mul_div_cancel_right₀ _ (sub_ne_zero.mpr z)]
  have a := mark_identifies d p l u₁ u₂ v w
  rwa [quotient_embed,quotient_embed,Wake.action,Complex.ofReal_inj] at a

end Sill
