module

public import Inlet.Matrix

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
namespace Chart
variable (s : Separate m I q v u) (l : Chart q v Q W K)
include s l

lemma radii (i j : ι) (t : j≠i) :
    distance Q i j * (K i j)^2=1 := by
  apply ((l.square i j).mul ((l.inv i j).pow 2)).eq Read.one
  have e := (tendsto_pi_nhds.mp s.limit j).sub (tendsto_pi_nhds.mp s.limit i)
  filter_upwards [e.eventually_ne (sub_ne_zero.mpr (s.away j i t))] with x j'
  have g := dot_pos j'
  rw [inv_pow,len,root_real,Real.sq_sqrt g.le]
  exact mul_inv_cancel₀ g.ne'

lemma initialQ (i : ι) (k : Idx) :
    atₑ 0 (Q i k)=pc (u i k)-px*pc (Four.force m u i k) := by
  exact (l.pos i k).start (Sail.vector s i k)

lemma initialW (i : ι) (k : Idx) :
    atₑ 0 (W i k)=pc (u i k) := (l.vel i k).start (s.speed i k)

lemma initialK (i j : ι) :
    atₑ 0 (K i j)=pc (len (u j-u i))⁻¹ * invr (chart m u i j) :=
  (l.inv i j).start (Sail.expect s i j).2

omit s in
omit [Fintype ι] in
lemma diagonal (i : ι) : K i i=0 := by
  apply (l.inv i i).eq Read.nil
  filter_upwards with t
  simp [len,root_real]

lemma balance (i : ι) (k : Idx) :
    Tide.Balance 0 (Q i k) (W i k) (sheet (forceMatrix m K) (fun j=>Q j k) i) :=
  Tide.horizontal (s.slope_at i k) (by simpa only [scaled] using l.pos i k)
    (l.vel i k) (l.force m i k)

lemma impulse (d : Badge h) (i : ι) (k : Idx) :
    Pulse (denom h) (atₑ 1 (Q i k)) (dye m u h i k) :=
  Tide.pulse d (s.slope_at i k) (by simpa only [scaled,mul_comm px] using s.lead i k)
    (Shadow.force_lead s i k) (Foam.signal d s i k) (by simpa only [scaled] using l.pos i k)

end Chart

namespace NormalChart
variable (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ i, u i ⬝ᵥ z=r)
    (a : NormalChart q v z r C D)
include s l e a

lemma initial (i : ι) : atₑ 0 (C i)=pc (b i ⬝ᵥ z) ∧ atₑ 0 (D i)=0 :=
  ⟨(a.pos i).start (s.normal_head l e i),(a.vel i).start (s.normal_speed l e i)⟩

lemma balance (k : Chart q v Q W K) (i : ι) :
    Tide.Balance 1 (C i) (D i) (sheet (forceMatrix m K) C i) :=
  Tide.vertical (s.normal l e i) (a.pos i) (a.vel i)
    (Read.sum (F:=fun j t=>grav m (atScale q t) i j*(height q z r j t-height q z r i t))
      _ (fun j _=>(k.source m i j).mul ((a.pos j).sub (a.pos i))))

end NormalChart

end Inlet
