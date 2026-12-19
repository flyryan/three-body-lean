module

public import Bank.Leading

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

def Pressure (a : ℝ) (G H : ps) := op 4 G=op 1 H-px*pc a*op 5 H

lemma pressure_rule {G H P Q R T : ps} {x z : ℝ}
    (b : op 1 (op 2 P)=R₀ k*G)
    (c : op 2 (op 3 Q)=G)
    (d : op 2 (op 3 R)=R₀ k*H)
    (e : op 3 (op 4 T)=H)
    (q : R₀ a * pc x*(R-R₀ k*T)=pc z*(P-R₀ k*Q)) :
    Pressure a (pc (2*z)*G) (pc (2*x)*H) := by
  exact Pier.identity (k:=k) (a:=a)
    (B:=pc (2*z)*P) (U:=pc (2*z)*Q) (R:=pc (2*x)*R) (V:=pc (2*x)*T)
    (by rw [op_C,op_C,b,mul_left_comm])
    (by rw [op_C,op_C,c])
    (by rw [op_C,op_C,d,mul_left_comm])
    (by rw [op_C,op_C,e])
    (by rw [map_mul,map_mul];linear_combination pc 2*q)

lemma pressure (l : Field m u b x y z k a P₀ B₀ C K) (p : Spot m X Y L)
    (o : Drift m X Y Z)
    (w₁ : Rate m u X ν₁) (w₂ : Rate m u Y ν₂)
    (e : Inside X Y (drive m (kernelR K 1) (liftR Y)))
    (v : Wave Y (layer B₀ 0) (R₀ k)) (j : Wave Y (layer B₀ 1) w)
    (c : Wave Y (layer C 0) 1) (r : Wave Y (layer C 1) f₁)
    (i₂ : Inside X Y (layer B₀ 2)) (i₃ : Inside X Y (layer C 2))
    (l' : Match m X Z B₀ C a k) :
    Pressure a (pc (2*link m Z Z)*chooseX m X Y K) (pc (2*link m X X)*chooseZ m Z Y K) := by
  have q₁ := first_test (A₁:=B₀) (n₀:=0) l p w₂ l.ylaw v j
  have q₂ := first_test (A₁:=C) (n₀:=1) l p w₂ l.zlaw c r
  have q₃ := next_test (A₁:=B₀) (n₀:=0) l p o w₁ w₂ e l.ylaw v j i₂
  have q₄ := next_test (A₁:=C) (n₀:=1) l p o w₁ w₂ e l.zlaw c r i₃
  rw [one_mul] at q₂ q₄
  exact pressure_rule (x:=link m X X) (z:=link m Z Z) (k:=k) (a:=a)
    (P:=testR m X (layer B₀ 2)) (Q:=testR m X (layer C 2))
    (R:=testR m Z (layer B₀ 3)) (T:=testR m Z (layer C 3))
    (G:=chooseX m X Y K) (H:=chooseZ m Z Y K)
    q₁ q₂ q₃ q₄ l'

end Bank
