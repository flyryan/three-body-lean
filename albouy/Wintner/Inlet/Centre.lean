module

public import Inlet.Starts

@[expose] public section
noncomputable section
namespace Inlet
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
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
def tangent2 (g : Profile) (α : ℂ) : ℂ := 2*g.1+2*g.2*α
structure Centre (g : Profile) (α : ℂ) : Prop where
  im : α.im≠0
  at_root : aeval α (curve g)=0

namespace Centre
variable (p : Centre g α)
include p

lemma nz : α ≠ 0 := fun z=>p.im (by rw [z];rfl)
lemma slope : tangent2 g α ≠ 0 := by
  intro j
  have v := vanish_linear (x:=g.1) (y:=g.2) p.im
    (by unfold tangent2 at j;linear_combination j/2)
  have u := p.at_root
  simp [Horizon.curve,v.1,v.2] at u

lemma regular {k : Profile} (n : k≠g) : aeval α (curve k) ≠ 0 :=
  fun u=>n (curve_unique p.im u p.at_root)

end Centre

variable (d : Route α (denom h) R)
include d

lemma curve_val (g : Profile) (c : ℝ) : Scaled R c 0 (poly g) (aeval α (curve g)) := by
  have j := (Scaled.one (c:=c) d).add d (by
    simpa [map_ofNat] using (((Scaled.lit d 2).mul d (Scaled.lit d g.1)).mul d (Scaled.ind d)) :
      Scaled R c 0 (2*pc g.1*px) (2*g.1*α))
  have v := j.add d (by
    simpa [sq] using (Scaled.lit d g.2).mul d ((Scaled.ind d).mul d (Scaled.ind d)) :
      Scaled R c 0 (pc g.2*px^2) (g.2*α^2))
  simpa [Horizon.curve,map_ofNat,poly] using v

lemma curve_lead (p : Centre g α) (c : ℝ) : Scaled R c (-2) (poly g) (tangent2 g α) := by
  have u := d.add (d.add d.one (d.mul (d.mul (d.lit 2) (d.lit g.1)) d.ind))
    (d.mul (d.lit g.2) (d.pow d.ind 2))
  rw [map_ofNat] at u
  refine ⟨_,u,?_⟩
  have t : Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have b : Tendsto (fun x:ℝ=>tangent2 g α + (g.2:ℂ)*(x:ℂ)^2) (𝓝[>] 0) (𝓝 (tangent2 g α)) :=
    by simpa using ((t.ofReal.pow 2).const_mul (g.2:ℂ)).const_add (tangent2 g α)
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with x (w:0<x)
  have eq := p.at_root
  simp [Horizon.curve,map_ofNat] at eq
  simp only [Ray,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply,Reef.point,Reef.real,
    tangent2,Complex.ofReal_ofNat]
  have y : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr w.ne'
  rw [zpow_neg,zpow_ofNat]
  field_simp
  linear_combination -eq

end Inlet
