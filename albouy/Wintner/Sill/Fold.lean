module

public import Sill.Turn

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
def skew (τ : Equiv.Perm ι) (p : ℝ) (T : ι→ℝ) := fun i=>T i-p*T (τ i)

omit [Fintype ι] in
lemma quotient_cut (J : Row ι ℂ) (b : Row ι ℝ) (y : V ℝ) (X : ι→ℝ) (i j : ι) :
    quotient X (tint (J-Inlet.embed b) y) i j =
      quotient X (tint J y) i j - ↑(slope X (angle b y) i j) := by
  rw [←quotient_embed]
  simp only [quotient,tint,Pi.sub_apply,sub_dotProduct]
  ring

lemma folded_ratio {p : ℝ} (w : Paired X (tint (J-Inlet.embed b) y) m u)
    (hp : p≠0) (f : ∀ i j, X (τ i)-X (τ j)=p*(X i-X j))
    (h : ∀ g i, rows m u g X (τ i)=p*rows m u g X i)
    (s : p^2=1) (i j : ι) :
    quotient X (tint J y) i j-quotient X (tint J y) (τ i) (τ j)=
      ↑(slope X (skew τ p (angle b y)) i j) := by
  have e (g : Profile) (_ : g∈bins m u) : rows m u g X (τ j)-rows m u g X (τ i)=
      p*(rows m u g X j-rows m u g X i) := by rw [h,h,mul_sub]
  have l : quotient X (tint (J-Inlet.embed b) y) (τ i) (τ j)=
      quotient X (tint (J-Inlet.embed b) y) i j := by
    rw [quotient,quotient,w _ _ _ _ _ e,f,Complex.ofReal_mul,show algebraMap ℝ ℂ p=(p:ℂ) from rfl,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hp)]
  rw [quotient_cut,quotient_cut] at l
  rw [show quotient X (tint J y) (τ i) (τ j) = _ from sub_eq_iff_eq_add.mp l]
  have b' (a : ℝ) : a / p = p*a := by
    rw [div_eq_iff hp]
    linear_combination -a*s
  rw [slope,slope,slope,f,div_mul_eq_div_div,b']
  simp only [skew,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

end Sill
