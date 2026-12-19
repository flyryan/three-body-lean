module

public import Bank.Field
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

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

def kernelR (K : ι→ι→bk) (n : ℕ) (i j : ι) := atₑ n (K i j ^ 3)
def drive (m : ι→ℝ) (M : ι→ι→ps) (E : ι→ps) : ι→ps :=
  sheet (fun i j=>pc (m j)*M i j) E

lemma prod0 (F H : bk) :
    atₑ 0 (F*H)=atₑ 0 F*atₑ 0 H := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

lemma prod1 (F H : bk) :
    atₑ 1 (F*H)=atₑ 0 F*atₑ 1 H+atₑ 1 F*atₑ 0 H := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

lemma prod2 (F H : bk) :
    atₑ 2 (F*H)=atₑ 0 F*atₑ 2 H+atₑ 1 F*atₑ 1 H+atₑ 2 F*atₑ 0 H := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

lemma prod3 (F H : bk) :
    atₑ 3 (F*H)=atₑ 0 F*atₑ 3 H+atₑ 1 F*atₑ 2 H+atₑ 2 F*atₑ 1 H+atₑ 3 F*atₑ 0 H := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

lemma pull0 (m : ι→ℝ) (K : ι→ι→bk) (C : ι→bk) :
    layer (pull m K C) 0=drive m (kernelR K 0) (layer C 0) := by
  funext i
  simp only [layer,pull,drive,kernelR,sheet,forceMatrix,
    map_sum,mul_assoc (bc _),PowerSeries.coeff_C_mul,prod0,map_sub]
  exact sum_congr rfl fun j _=>by ring

lemma pull1 (m : ι→ℝ) (K : ι→ι→bk) (C : ι→bk) :
    layer (pull m K C) 1=drive m (kernelR K 0) (layer C 1)+
      drive m (kernelR K 1) (layer C 0) := by
  funext i
  simp only [layer,pull,drive,kernelR,sheet,forceMatrix,Pi.add_apply,
    map_sum,mul_assoc (bc _),PowerSeries.coeff_C_mul,prod1,map_sub,←sum_add_distrib]
  exact sum_congr rfl fun j _=>by ring

lemma pull2 (m : ι→ℝ) (K : ι→ι→bk) (C : ι→bk) :
    layer (pull m K C) 2=drive m (kernelR K 0) (layer C 2)+
      drive m (kernelR K 1) (layer C 1)+
      drive m (kernelR K 2) (layer C 0) := by
  funext i
  simp only [layer,pull,drive,kernelR,sheet,forceMatrix,Pi.add_apply,
    map_sum,mul_assoc (bc _),PowerSeries.coeff_C_mul,prod2,map_sub,←sum_add_distrib]
  exact sum_congr rfl fun j _=>by ring

end Bank
