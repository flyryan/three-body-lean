module

public import Inlet.Series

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
def column (Q : Row ι bk) (x : V ℝ) (i : ι) : bk :=
  Q i ⬝ᵥ fun k=>bc (pc (x k))
def strip (f : ℝ → ι → ℝ) (H : ι→bk) := ∀ i, Read (fun t=>f t i) (H i)
def showsV (f : ℝ → V ℝ) (v : V bk) := ∀ i, Read (fun t=>f t i) (v i)

section
omit [Fintype ι]
variable {f g : ℝ→ι→ℝ}
lemma by_axis {F : ℝ → Row ι ℝ} (w : ∀ i k, Read (fun t=>F t i k) (Q i k)) (x : V ℝ) :
    strip (fun t=>angle (F t) x) (column Q x) :=
  fun i=>read_dot (w i) (fun k=>Read.fixed (x k))
lemma strip.agree (w : strip f C) (u : f =ᶠ[atTop] g) : strip g C :=
  fun i=>(w i).congr (u.mono fun _ k=>congrFun k i)
lemma strip.add (w : strip f C) (u : strip g D) : strip (fun t=>f t+g t) (C+D) :=
  fun i=>(w i).add (u i)
lemma strip.trim (w : strip f C) (σ : Label→ι) :
    showsV (fun t=>cut σ (f t)) (cut σ C) :=
  fun i=>(w (σ i.succ)).sub (w (σ 0))
end

lemma strip.action {f : ℝ→ι→ℝ} {P : ℝ→ι→ι→ℝ} (w : strip f C)
    (p : ∀ i j, Read (fun t=>P t i j) (K i j)) :
    strip (fun t=>sheet (P t) (f t)) (sheet K C) :=
  fun i=>read_force (f:=f) (P:=P) i (p i) w

variable {f a w : ℝ→V ℝ} {U V' W' : V bk}

lemma showsV.cross (j : showsV f U) (k : showsV a V') :
    showsV (fun t=>f t ⨯₃ a t) (U ⨯₃ V') := by
  intro i
  fin_cases i
  · exact ((j 1).mul (k 2)).sub ((j 2).mul (k 1))
  · exact ((j 2).mul (k 0)).sub ((j 0).mul (k 2))
  exact ((j 0).mul (k 1)).sub ((j 1).mul (k 0))

lemma showsV.det (j : showsV f U) (k : showsV a V') (l : showsV w W') :
    Read (fun t=>tri (f t) (a t) (w t)) (tri U V' W') := read_dot j (k.cross l)

lemma nat_read (n : ℕ) : Read (fun _ : ℝ=>(n:ℝ)) (n:bk) := by
  simpa using Read.fixed (n:ℝ)

end Inlet
