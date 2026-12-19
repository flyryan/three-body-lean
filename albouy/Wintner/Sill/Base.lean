module

public import Sill.Tones
public import Beam.FlatTail
public import Wake.Companion

@[expose] public section
noncomputable section
namespace Sill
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
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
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
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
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
variable {s : ℝ}
lemma norm_const (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ i, u i ⬝ᵥ z=r) (t : aligned u b y z) (i : ι) :
    Tendsto (fun w=>w^3*angle (force m (q w)) z i) atTop (𝓝 (angle (force m u) y i)) := by
  have d (j : ι) : PowerSeries.constantCoeff (invr (Sail.chart m u i j))=1 :=
    Foam.reciprocal_one (branches s _ (tagged m u i j))
  have h := (normal_force s l e i).lim
  rw [←sheet_grav,←sheet_shift (grav m u) t]
  simpa only [sheet,Sail.predicted,col,map_sum,map_mul,map_sub,map_pow,PowerSeries.constantCoeff_C,d,
    one_pow,mul_one] using h

variable (d : Deck m u b L x y z k a)
include d

lemma shape : L.res (force m u)=0 := by
  rw [L.by_column]
  intro k
  apply (d.hX.both d.hY d.first).both (d.hX.both d.hY d.rate) (p:=x k) (r:=y k)
  intro i j
  have w := d.axes (force m u i-force m u j) (by rw [sub_dotProduct,d.normal,d.normal,sub_zero])
  simp only [sub_dotProduct] at w
  simpa only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,angle,add_comm,mul_comm]
    using congrFun w k

lemma vanishing (s : Separate m I q v u) (l : Gives m q u b) (i : ι) :
    Tendsto (fun w=>w*L.err (angle (q w) z) i) atTop (𝓝 0) := by
  have a : L.Holds (angle b z) :=
    d.hY.both d.hY (p:=1) (r:=0) (fun i j=>by rw [d.tilt i j,one_mul,zero_mul,add_zero])
  have n := stop s l d.fit (shape d) i z
  rw [a i] at n
  apply Beam.tiny n
  have h := err_limit (f:=fun w=>w^3 • angle (force m (q w)) z)
    (d.hX.both d.hY d.rate) (norm_const s l (d.uniform' L.o) d.tilt) i
  simpa only [err_scale] using h

lemma held (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) : L.Holds (angle b y) := by
  intro i
  have X := (stop s l d.fit (shape d) i x).start
  have Y := (stop s l d.fit (shape d) i y).start
  have Z := vanishing d s l i
  have A w := first_column s w
  have B := Sail.measure (f:=fun t=>angle (atScale q t) y)
    (g:=fun t i=>height q z (u L.o ⬝ᵥ z) i t) (B:=col (angle b z))
    L (A y) (s.normal_head l (d.uniform' L.o))
  have C := Sail.measure (f:=fun t=>angle (atScale q t) x)
    (g:=fun t i=>height q z (u L.o ⬝ᵥ z) i t) (B:=col (angle b z))
    L (A x) (s.normal_head l (d.uniform' L.o))
  have D := Sail.measure (f:=fun t=>angle (atScale q t) x)
    (g:=fun t=>angle (atScale q t) y) L (A x) (A y)
  have h := ((X.mul B.lim).sub (Y.mul C.lim)).add (Z.mul D.lim)
  have h' := h.congr' (f₂:=fun _=>0) (by
    filter_upwards [e,eventually_gt_atTop 0] with t k ht
    exact identity k L x y z i ht _)
  have w := tendsto_nhds_unique h' tendsto_const_nhds
  rw [Sail.floor d.tilt d.first,Sail.side d.tilt d.rate] at w
  simpa [d.base] using w

end Sill
