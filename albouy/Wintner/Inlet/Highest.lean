module

public import Inlet.Light

@[expose] public section
noncomputable section
namespace Inlet
open Set Filter Topology Polynomial

open Four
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
open Tide Reef Foam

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
/-- Only the six terms linear in jerk have weight five. -/
lemma highest (d : Route α (denom h) R)
    {x y z a b l p q r u v w : ve} {X Y Z A B L P Q T U V W : vz}
    (hx : Lit R c 0 x X) (hy : Lit R c 0 y Y) (hz : Lit R c 0 z Z)
    (ha : Lit R c 0 a A) (hb : Lit R c 0 b B) (hl : Lit R c 0 l L)
    (hp : Lit R c 3 p P) (hq : Lit R c 3 q Q) (hr : Lit R c 3 r T)
    (hu : Lit R c 5 u U) (hv : Lit R c 5 v V) (hw : Lit R c 5 w W)
    (e : weighted bx x y z a b l p q r u v w = 0) :
    weighted 0 X Y Z A B L 0 0 0 U V W = 0 := by
  have z1 := (hu.det d hb hz)
  have z2 := (ha.det d hv hz)
  have z3 := (hu.det d hy hl)
  have z4 := (ha.det d hy hw)
  have z5 := (hx.det d hv hl)
  have z6 := (hx.det d hb hw)
  have z7 := (hp.det d hb hl)
  have z8 := (ha.det d hq hl)
  have z9 := (ha.det d hb hr)
  have z10 := (hp.det d hq hz)
  have z11 := (hp.det d hy hr)
  have z12 := (hx.det d hq hr)
  have t := ((((z1.add d z2).add d z3).add d
    z4).add d z5).add d z6
  have i := (Lit.nat d 5).mul d
    ((z7.add d z8).add d z9)
  have j := ((Lit.nat d 2).mul d (Signal.variableX d)).mul d
    ((z10.add d z11).add d z12)
  have k := (t.add d (i.bump (by decide))).add d (j.bump (by decide))
  have zero₂ (u v : vz) : tri u 0 v=0 := by rw [cycle,tri_zero]
  have zero₃ (u v : vz) : tri u v 0=0 := by rw [cycle,cycle,tri_zero]
  rw [weighted] at e
  simp only [weighted,tri_zero,zero₂,zero₃,add_zero,mul_zero]
  simp only [Nat.cast_ofNat,e,add_zero] at k
  exact k.inject d

end Inlet
