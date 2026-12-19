module

public import Bank.AxesFull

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

variable {j : ι}
omit [Fintype ι] in
lemma readsquare (j₀ : Chart q v Q W K) (i j : ι) :
    Read (fun t=>(atScale q t j-atScale q t i) ⬝ᵥ (atScale q t j-atScale q t i))
      (distance Q i j) := j₀.square i j

lemma metric (d : Deck m u b L x y z k a) (j₀ : Chart q v Q W K)
    (c : NormalChart q v z r C D) (i j : ι) :
    distance Q i j=(column Q x j-column Q x i)^2+(column Q y j-column Q y i)^2+
      bc (pc (z ⬝ᵥ z)⁻¹)*(bx*(C j-C i))^2 := by
  have l (w : V ℝ) := by_axis (F:=atScale q) j₀.pos w
  apply (readsquare j₀ i j).eq (((((l x j).sub (l x i)).pow 2).add
    (((l y j).sub (l y i)).pow 2)).add
      ((Read.fixed _).mul (((c.pos j).sub (c.pos i)).shift.pow 2)))
  filter_upwards with t
  rw [sizes d]
  simp only [angle,atScale,height,Pi.smul_apply,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    div_eq_mul_inv]
  ring

def slab {A : Type} [CommRing A] (p q r d e f s t u : A) :=
  p*(e*u-t*f)-q*(d*u-s*f)+r*(d*t-e*s)

lemma kernel {p q r d e f s t u α β γ : ℝ}
    (h : α≠0 ∨ β≠0 ∨ γ≠0) (l : α*p+β*d+γ*s=0)
    (j : α*q+β*e+γ*t=0) (k : α*r+β*f+γ*u=0) : slab p q r d e f s t u=0 := by
  unfold slab
  rcases h with a|b|c
  · apply mul_left_cancel₀ a
    linear_combination (e*u-t*f)*l-(d*u-s*f)*j+(d*t-e*s)*k
  · apply mul_left_cancel₀ b
    linear_combination (r*t-q*u)*l+(p*u-r*s)*j+(q*s-p*t)*k
  apply mul_left_cancel₀ c
  linear_combination (q*f-r*e)*l+(r*d-p*f)*j+(p*e-q*d)*k

def build (m X : ι→ℝ) (q : ℝ→Row ι ℝ) (n : V ℝ) (t : ℝ) :=
  ∑ i,m i*X i*(atScale q t i ⬝ᵥ n)

lemma flatten (d : Deck m u b L x y z k a) (p : ∑ i,m i*X i=0)
    (t : ℝ) (e : ∀ i j,(q t i-q t j) ⬝ᵥ n=0) :
    (x ⬝ᵥ n)*build m X q x t+(y ⬝ᵥ n)*build m X q y t+
      (z ⬝ᵥ n/(z ⬝ᵥ z))*build m X q z t=0 := by
  have l (i : ι) : (atScale q t i-atScale q t L.o) ⬝ᵥ n=0 := by
    rw [atScale,Pi.smul_apply,Pi.smul_apply,←smul_sub,smul_dotProduct,e,smul_zero]
  have j (w : V ℝ) : build m X q w t=∑ i,m i*X i*((atScale q t i-atScale q t L.o) ⬝ᵥ w) := by
    simp only [sub_dotProduct,mul_sub,sum_sub_distrib,←sum_mul,p,zero_mul,sub_zero,build]
  simp only [j,mul_sum,←sum_add_distrib]
  apply sum_eq_zero
  intro i _
  linear_combination (m i*X i)*decompose d _ (l i)

end Bank
