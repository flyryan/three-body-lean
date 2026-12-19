module

public import Bank.Axes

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

variable (d : Deck m u b L x y z k a)
include d


lemma square_pos : 0<z ⬝ᵥ z := dot_pos d.nz

lemma yz : y ⬝ᵥ z=0 := by
  obtain ⟨i,j,r,_⟩ := uneven d.base
  have l : (UY i-UY j)*(y ⬝ᵥ z)=0 := by
    have h := d.flat i j
    rw [d.axes _ h,add_dotProduct,smul_dotProduct,smul_dotProduct,d.xz,
      smul_zero,add_zero,sub_dotProduct,smul_eq_mul] at h
    exact h
  exact (mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr r)

lemma basis (w : V ℝ) :
    w=(w ⬝ᵥ y) • y+(w ⬝ᵥ x) • x+(w ⬝ᵥ z/(z ⬝ᵥ z)) • z := by
  suffices e : w-(w ⬝ᵥ z/(z ⬝ᵥ z)) • z=(w ⬝ᵥ y) • y+(w ⬝ᵥ x) • x from
    sub_eq_iff_eq_add.mp e
  have h : (w-(w ⬝ᵥ z/(z ⬝ᵥ z)) • z) ⬝ᵥ z=0 := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ (square_pos d).ne',sub_self]
  rw [d.axes _ h,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_comm z y,dotProduct_comm z x,yz d,d.xz,smul_zero,sub_zero,sub_zero]

lemma sizes (w : V ℝ) :
    w ⬝ᵥ w = (w ⬝ᵥ x)^2+(w ⬝ᵥ y)^2+(z ⬝ᵥ z)⁻¹*(w ⬝ᵥ z)^2 := by
  conv_lhs => arg 2; rw [basis d w]
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,div_eq_mul_inv]
  ring

lemma decompose (w : V ℝ) (h : w ⬝ᵥ n=0) :
    (x ⬝ᵥ n)*(w ⬝ᵥ x)+(y ⬝ᵥ n)*(w ⬝ᵥ y)+(z ⬝ᵥ n/(z ⬝ᵥ z))*(w ⬝ᵥ z)=0 := by
  rw [basis d w] at h
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,div_eq_mul_inv] at *
  linear_combination h

lemma ray_nonzero (h : n≠0) :
    x ⬝ᵥ n≠0 ∨ y ⬝ᵥ n≠0 ∨ z ⬝ᵥ n/(z ⬝ᵥ z)≠0 := by
  by_contra! p
  apply h
  rw [basis d n,dotProduct_comm n x,dotProduct_comm n y,dotProduct_comm n z,p.1,p.2.1,p.2.2,
    zero_smul,zero_smul,zero_smul,zero_add,zero_add]

end Bank
