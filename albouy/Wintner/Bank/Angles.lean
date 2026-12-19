module

public import Bank.Pivot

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

def left (a k : ℝ) (g : Profile) : ℝ := 1-portionY a k g

lemma len_pos (d : Deck m u b L x y z k a) (j₁ : j≠i) : 0<len (u j-u i) := by
  rw [len,root_real]
  exact Real.sqrt_pos.mpr (dot_pos (sub_ne_zero.mpr (d.disjoint j i j₁)))

lemma unit_square {x y r : ℝ} (p : x^2=r*y^2) (e : 0<y) :
    (pc x)^2*(pc y⁻¹)^2=pc r := by
  rw [←map_pow,←map_pow,←map_mul,p]
  congr 1
  field_simp

lemma left_val (d : Deck m u b L x y z k a) (h : tag m u i j=g) (p : j≠i) :
    pc (AX j-AX i)^2*(pc (len (u j-u i))⁻¹)^2=pc (left a k g) := by
  rw [site,Ridge.diff,←h]
  exact unit_square (sizeX d i j) (len_pos d p)

lemma right_val (d : Deck m u b L x y z k a) (h : tag m u i j=g) (p : j≠i) :
    pc (AY j-AY i)^2*(pc (len (u j-u i))⁻¹)^2=pc (portionY a k g) := by
  rw [site,Ridge.diff,←h]
  exact unit_square (sizeY d i j) (len_pos d p)

lemma stripe_val (h : tag m u i j=g) :
    pc (stripe m u g i j)=(pc (len (u j-u i))⁻¹)^3 := by
  simp only [stripe,h,↓reduceIte,stone,map_pow]

lemma N_val (h : tag m u i j=g) :
    pc (Loom.N m u x y g i j)=
      pc (AX j-AX i)*pc (AY j-AY i)*(pc (len (u j-u i))⁻¹)^5 := by
  simp only [Loom.N,site,Ridge.diff,h,↓reduceIte,div_eq_mul_inv,←inv_pow,map_mul,map_pow]

lemma first_edge {X Y Z f d w s L P Q t β γ : ps}
    (x : X^2*L^2=P) (y : Y^2*L^2=Q) :
    (-3)*(d*X*(f*X+(Z+β*Y))+s*Y*(w*Y+γ*X))*(L*t)^5*Y=
    (-3)*t^5*((d*f*P+s*w*Q)*(L^3*Y)+(d*β+s*γ)*Q*(L^3*X)+d*(X*Y*L^5*Z)) := by
  rw [←x,←y]
  ring

end Bank
