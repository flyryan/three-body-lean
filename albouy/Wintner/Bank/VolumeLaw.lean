module

public import Bank.Columns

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

def Match (m X Z : ι→ℝ) (B C : ι→bk) (a k : ℝ) :=
  R₀ a * pc (link m X X)*(testR m Z (layer B 3) - R₀ k*testR m Z (layer C 3))=
    pc (link m Z Z)*(testR m X (layer B 2)-R₀ k*testR m X (layer C 2))

lemma get_match (d : Left m u b L x y z k a) (l : Field m u b x y z k a P₀ B₀ C K)
    (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η)
    (h : Stray AX TY (layer P₀ 1) f) (v : Split AX AY (layer B₀ 1) (pc γ) w)
    (c : Wave AY (layer C 1) f₁)
    (i₂ : Inside AX AY (layer B₀ 2)) (i₃ : Inside AX AY (layer C 2)) :
    γ=0 ∧ Match m AX Z B₀ C a k := by
  have p := around d.deck
  have e : Inside AX AY (layer B₀ 1) := ⟨_,_,v⟩
  have j := o.drift
  have r₀ := link_comm m AX Z
  have r₁ := link_comm m AY Z
  have l₀ : link m Z AX=0 := r₀.symm.trans j.xzero
  have b₀ : link m Z AY=0 := r₁.symm.trans j.yzero
  have i := ranked (l.plane Z j.center)
    (w:=R₀ a * pc (link m AX AX)) (u:=pc (link m AY AY)) (f:=R₀ k)
    (v:=pc (link m Z Z))
    (by rw [weigh_coeff,l.x0.test p.zeroX L.o])
    (by rw [weigh_coeff,l.x0.test j.center L.o,l₀,map_zero,mul_zero])
    (by rw [weigh_coeff,side_zero o h L.o])
    (by rw [weigh_coeff,l.y0.test p.zeroX L.o,p.normal,map_zero,mul_zero])
    (by rw [weigh_coeff,l.y0.test p.zeroY L.o])
    (by rw [weigh_coeff,l.y0.test j.center L.o,b₀,map_zero,mul_zero])
    (by rw [weigh_coeff,e.zero j L.o])
    (by rw [weigh_coeff,i₂.zero j L.o])
    (by rw [weigh_coeff,l.z0.test p.zeroX L.o,p.normal,map_zero,mul_zero])
    (by rw [weigh_coeff,c.test p.zeroX L.o,p.normal,map_zero,mul_zero])
    (by rw [weigh_coeff,l.z0.test p.zeroY L.o,one_mul])
    (by rw [weigh_coeff,l.z0.test j.center L.o,b₀,map_zero,mul_zero])
    (by rw [weigh_coeff,c.test j.center L.o,b₀,map_zero,mul_zero])
    (by rw [weigh_coeff,i₃.zero j L.o])
    (pos_ne p.positiveY) (pos_ne (reserve d o))
  simp only [weigh_coeff] at i
  refine ⟨?_,i.2⟩
  have t := i.1
  rw [v.test p.zeroX L.o,p.normal,map_zero,mul_zero,add_zero] at t
  exact (map_eq_zero_iff _ PowerSeries.C_injective).mp
    ((mul_eq_zero.mp t).resolve_right (pos_ne p.positiveX))

end Bank
