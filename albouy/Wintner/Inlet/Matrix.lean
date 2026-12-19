module

public import Inlet.Chart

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
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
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
variable {f g : ℝ → V ℝ} {A B : V bk}
omit [Fintype ι] in
lemma read_dot (a : ∀ k, Read (fun t=>f t k) (A k)) (l : ∀ k, Read (fun t=>g t k) (B k)) :
    Read (fun t=>f t ⬝ᵥ g t) (A ⬝ᵥ B) := by
  simp only [Matrix.vec3_dotProduct]
  exact (((a 0).mul (l 0)).add ((a 1).mul (l 1))).add ((a 2).mul (l 2))

lemma read_force {f : ℝ→ι→ℝ} {A : ι→bk}
    {P : ℝ→ι→ι→ℝ} {L : ι→ι→bk} (i : ι)
    (p : ∀ j, Read (fun t=>P t i j) (L i j))
    (x : ∀ k, Read (fun t=>f t k) (A k)) :
    Read (fun t=>sheet (P t) (f t) i) (sheet L A i) :=
  Read.sum (F:=fun j t=>P t i j*(f t j-f t i)) _ (fun j _=>(p j).mul ((x j).sub (x i)))

namespace Chart
variable (l : Chart q v Q W K)
include l
omit [Fintype ι] in
lemma square (i j : ι) :
    Read (fun t=>(atScale q t j-atScale q t i) ⬝ᵥ (atScale q t j-atScale q t i))
      (distance Q i j) :=
  read_dot (fun k=>(l.pos j k).sub (l.pos i k)) (fun k=>(l.pos j k).sub (l.pos i k))

omit [Fintype ι] in
lemma radial (i j : ι) :
    Read (fun t=>(v t j-v t i) ⬝ᵥ (atScale q t j-atScale q t i)) ((W j-W i) ⬝ᵥ (Q j-Q i)) :=
  read_dot (fun k=>(l.vel j k).sub (l.vel i k)) (fun k=>(l.pos j k).sub (l.pos i k))

omit [Fintype ι] in
lemma source (m : ι → ℝ) (i j : ι) :
    Read (fun t=>grav m (atScale q t) i j) (forceMatrix m K i j) :=
  (Read.fixed (m j)).mul ((l.inv i j).pow 3)

omit [Fintype ι] in
lemma sourceRate (m : ι → ℝ) (i j : ι) :
    Read (fun t=>Sail.rate m (atScale q t) (v t) i j) (rateMatrix m Q W K i j) :=
  ((Read.fixed (-3*m j)).mul (l.radial i j)).mul ((l.inv i j).pow 5)

lemma force (m : ι → ℝ) (i : ι) (k : Idx) :
    Read (fun t=>Four.force m (atScale q t) i k)
      (sheet (forceMatrix m K) (fun j=>Q j k) i) := by
  simp only [Four.force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  exact Read.sum (F:=fun j t=>grav m (atScale q t) i j*(atScale q t j k-atScale q t i k))
    univ (fun j _=>(l.source m i j).mul ((l.pos j k).sub (l.pos i k)))

end Chart

end Inlet
