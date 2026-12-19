module

public import Bank.Sweep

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

/-- Determinant restrictions for the incomplete first two layers. -/
theorem ranked {P Q R X Y Z A B C : bk} {w u v : ps}
    (c : slab P Q R X Y Z A B C=0)
    (p : atₑ 0 P=w)
    (r : atₑ 0 R=0) (s : atₑ 1 R=v)
    (x : atₑ 0 X=0) (y : atₑ 0 Y=f*u)
    (z : atₑ 0 Z=0) (za : atₑ 1 Z=0) (zb : atₑ 2 Z=0)
    (a : atₑ 0 A=0) (aa : atₑ 1 A=0)
    (b : atₑ 0 B=u)
    (k : atₑ 0 C=0) (ka : atₑ 1 C=0) (kb : atₑ 2 C=0)
    (h : u≠0) (l : v≠0) :
    atₑ 1 X=0 ∧ w*(atₑ 3 Z-f*atₑ 3 C)=v*(atₑ 2 X-f*atₑ 2 A) := by
  have first : atₑ 1 X=0 := by
    have e := congrArg (atₑ 2) c
    simp only [slab,prod2,prod1,prod0,map_add,map_sub,r,s,x,z,za,zb,a,aa,b,k,ka,kb,
      mul_zero,zero_mul,zero_add,add_zero,map_zero,sub_zero,sub_self] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left l)).resolve_right h
  refine ⟨first,?_⟩
  have e := congrArg (atₑ 3) c
  simp only [slab,prod3,prod2,prod1,prod0,map_add,map_sub,p,r,s,x,first,y,z,za,zb,
    a,aa,b,k,ka,kb,mul_zero,zero_mul,zero_add,add_zero,map_zero,sub_zero,sub_self] at e
  apply mul_left_cancel₀ h
  linear_combination -e

lemma side_zero (o : Offset m X Y Z T U ρ β γ η)
    (s : Stray X (Z+β • Y) E f) (i : ι) :
    testR m Z E=pc (link m Z Z) := by
  have g := o.drift
  have u : link m Z (Z+β • Y)=link m Z Z+β*link m Z Y := by
    simp only [link,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _=>by ring
  rw [s.test g.center i,u,link_comm _ Z X,link_comm _ Z Y,g.xzero,g.yzero]
  simp

lemma pos_ne (p : 0<link m X X) : pc (link m X X)≠0 :=
  (map_ne_zero_iff _ PowerSeries.C_injective).mpr p.ne'

end Bank
