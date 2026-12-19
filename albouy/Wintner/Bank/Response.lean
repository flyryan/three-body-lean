module

public import Bank.Transpose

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

lemma twice_drive (m : ι→ℝ) (E : ι→ps) (M : ι→ι→ps) :
    (2:ps) • drive m M E=drive m ((2:ps) • M) E := by
  funext i
  simp only [drive,sheet,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _=>by ring

lemma whole (d : Deck m u b L x y z k a) (l : Field m u b x y z k a P₀ B₀ C K)
    (h : Stray AX T (layer P₀ 1) f) (v : Wave AY (layer B₀ 1) w) :
    2*chooseZ m Z AY K=
      ∑ g∈bins m u,testR m Z (crossValue m u x y z a k P₀ B₀ T g f w) := by
  rw [chooseZ,←testR_mul,twice_drive]
  rw [yield_all m u _ _ (fun g=>crossValue m u x y z a k P₀ B₀ T g f w),testR_sum]
  intro g _
  apply (emit m u x y z a k P₀ B₀ T g f w).congr _ rfl
  intro i j e
  rw [←edge2 d l h v e]
  simp only [edgeR,Pi.smul_apply,smul_eq_mul,mul_assoc]

def traceCoeff (m : ι→ℝ) (u : Row ι ℝ) (Y Z T : ι→ℝ) (g : Profile) :=
  -3*link m Z (flow m (tracer m u T g) Y)

lemma reduced (d : Left m u b L x y z k a) (j : Drift m AX AY Z)
    (i₂ : Inside AX AY (layer B₀ 2))
    (c : flow m (Loom.N m u x y g) Z=0) (p : g∈bins m u) (P : ι→bk) (f w : ps) (T : ι→ℝ) :
    testR m Z (crossValue m u x y z a k P B₀ T g f w)=
      pc (traceCoeff m u AY Z T g)*traceWeight a k g := by
  have h := parallel_y d p
  have v := opR_inside i₂ (parallel_x d p) h
  have t := h.link_mul m Z (by rw [link_comm];exact j.yzero)
  simp only [crossValue,testR_add,testR_mul,testR_lift,
    vanished (alternate _ _ _ _ _) c,v.zero j L.o,t,dotted (alternate _ _ _ _ _) c,
    map_zero,mul_zero,zero_add,traceCoeff,map_mul,map_neg,map_ofNat]
  ring

lemma responds (d : Left m u b L x y z k a) (l : Field m u b x y z k a P₀ B₀ C K)
    (h : Stray AX T (layer P₀ 1) f) (v : Wave AY (layer B₀ 1) w) (j : Drift m AX AY Z)
    (i₂ : Inside AX AY (layer B₀ 2)) (u₀ : ∀ g∈bins m u,flow m (Loom.N m u x y g) Z=0) (p : β≠0) :
    pc (2*link m AX AX)*chooseZ m Z AY K=
      pc β*∑ g∈bins m u,Pier.second a (left a k g)
        (link m AX AX*traceCoeff m u AY Z T g/β) g := by
  rw [map_mul,map_ofNat,mul_comm (2:ps),mul_assoc,whole d.deck l h v,mul_sum,mul_sum]
  apply sum_congr rfl
  intro g e
  rw [reduced d j i₂ (u₀ _ e) e, Pier.second,←mul_assoc (pc β),←map_mul,
    mul_div_cancel₀ _ p,map_mul,traceWeight,mul_assoc (pc (link m AX AX))]

end Bank
