module

public import Bank.Plane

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

section
omit [Fintype ι]

lemma Inside.sub (d : Inside X Y E) (a : Inside X Y F₀) : Inside X Y (E-F₀) := by
  simpa [sub_eq_add_neg] using d.both (a.times (-1))

lemma Inside.der (d : Inside X Y E) : Inside X Y (fun i=>δ (E i)) := by
  obtain ⟨f,w,d⟩ := d
  refine ⟨δ f,δ w,fun i j=>?_⟩
  rw [←map_sub,d i j,map_add,δ_right,δ_right]

lemma Inside.tick (d : Inside X Y E) (n : ℕ) : Inside X Y (fun i=>op n (E i)) := by
  obtain ⟨f,w,d⟩ := d
  refine ⟨op n f,op n w,fun i j=>?_⟩
  rw [←Pier.sub,d i j,Pier.add,op_right,op_right]

lemma Inside.recover (l : 0<n₀) (d : Inside X Y (fun i=>op n₀ (op (n₀+1) (E i)))) :
    Inside X Y E := by
  obtain ⟨f,w,d⟩ := d
  refine ⟨drip n₀ f,drip n₀ w,fun i j=>?_⟩
  have a := congrArg (drip n₀) (d i j)
  rw [←Pier.sub,←Pier.sub,Bank.recover _ _ l,drip_sum,drip_scale,drip_scale] at a
  exact a

lemma advance (s : ∀ i,SpeedLaw n₀ (A₁ i) (B₁ i))
    (r : Inside X Y (layer A₁ 0)) (t : Inside X Y (layer A₁ 1))
    (g : Inside X Y (layer B₁ 1)) : Inside X Y (layer A₁ 2) := by
  apply Inside.recover (n₀:=0+1+n₀) (by omega)
  have l := (g.both (t.der.tick (0+2+n₀))).sub (r.der.sub (t.tick (0+n₀))).der
  convert l using 1
  funext i
  rw [show 0+1+n₀+1=0+2+n₀ by omega]
  exact (s i).next 0

end

lemma two_planes (l : Field m u b x y z k a P₀ B₀ C K) (w₁ : Rate m u AX ν₁) (w₂ : Rate m u AY ν₂)
    (z₀ : Inside AX AY (drive m (kernelR K 1) (liftR AY)))
    (v : Split AX AY (layer B₀ 1) (pc γ) w) (c : Wave AY (layer C 1) f₁) :
    Inside AX AY (layer B₀ 2) ∧ Inside AX AY (layer C 2) := by
  have t : Inside AX AY (layer B₀ 1) := ⟨_,_,v⟩
  exact ⟨advance l.ylaw (l.y0.below _) t (first_drive l w₁ w₂ z₀ l.y0 t),
    advance l.zlaw (l.z0.below _) (c.below _) (first_drive l w₁ w₂ z₀ l.z0 (c.below _))⟩

end Bank
