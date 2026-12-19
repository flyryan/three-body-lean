module

public import Inlet.Vector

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
lemma weighted_read {x y z a b c p q r u v w : ℝ → V ℝ}
    {X Y Z A B C P Q R U V W : Tilt.V bk}
    (hx : showsV x X) (hy : showsV y Y) (hz : showsV z Z)
    (ha : showsV a A) (hb : showsV b B) (hc : showsV c C)
    (hp : showsV p P) (hq : showsV q Q) (hr : showsV r R)
    (hu : showsV u U) (hv : showsV v V) (hw : showsV w W) :
    Read (fun t => weighted (1/t) (x t) (y t) (z t) (a t) (b t) (c t)
      (p t) (q t) (r t) (u t) (v t) (w t))
      (weighted bx X Y Z A B C P Q R U V W) := by
  have s := (((((hu.det hb hz).add (ha.det hv hz)).add (hu.det hy hc)).add
    (ha.det hy hw)).add (hx.det hv hc)).add (hx.det hb hw)
  have i := (nat_read 5).mul (((hp.det hb hc).add (ha.det hq hc)).add (ha.det hb hr))
  have j := ((nat_read 2).mul Read.eps).mul (((hp.det hq hz).add (hp.det hy hr)).add (hx.det hq hr))
  simpa only [weighted,Nat.cast_ofNat] using (s.add i).add j

end Inlet
