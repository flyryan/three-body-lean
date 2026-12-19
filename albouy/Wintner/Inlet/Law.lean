module

public import Inlet.Projections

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
omit [Fintype ι] in
lemma NormalChart.row_pos (a : NormalChart q v z r C D) (σ : Label→ι) :
    showsV (fun t=>row (q t ∘ σ) z) (cut σ C) := by
  have w : strip (fun t i=>height q z r i t) C := a.pos
  intro i
  simpa only [height,Beam.cut,sub_sub_sub_cancel_right,Function.comp_apply,row_entry'] using w.trim σ i

omit [Fintype ι] in
lemma NormalChart.row_vel (a : NormalChart q v z r C D) (σ : Label→ι) :
    showsV (fun t=>t • row (v t ∘ σ) z) (cut σ D) := by
  have w : strip (fun t i=>t*vert v z r i t) D := a.vel
  intro i
  simpa only [vert,Beam.cut,←mul_sub,sub_sub_sub_cancel_right,Function.comp_apply,
    row_entry',Pi.smul_apply,smul_eq_mul] using w.trim σ i

/-- The fourth derivative of the instantaneous volume constraint, with the normal
    coordinate and its derivatives magnified by one additional power of time. -/
def combo {F : Type} [CommRing F] (t : F) (σ : Label→ι) (X Y Z U V W : ι→F)
    (P S : ι→ι→F) : F :=
  Horizon.weighted t (cut σ X) (cut σ Y) (cut σ Z) (cut σ U) (cut σ V) (cut σ W)
    (cut σ (sheet P X)) (cut σ (sheet P Y)) (cut σ (sheet P Z))
    (cut σ (sheet S X + sheet P U)) (cut σ (sheet S Y + sheet P V))
    (cut σ (sheet S Z + sheet P W))

lemma Chart.law (l : Chart q v Q W K) (a : NormalChart q v z r C D)
    (s : Separate m I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (x y : V ℝ) (σ : Label→ι) :
    combo bx σ (column Q x) (column Q y) C (column W x) (column W y) D
      (forceMatrix m K) (rateMatrix m Q W K)=0 :=
  (weighted_read (l.row_pos x σ) (l.row_pos y σ) (a.row_pos σ) (l.row_vel x σ)
    (l.row_vel y σ) (a.row_vel σ) (l.row_acceleration (m:=m) x σ)
    (l.row_acceleration (m:=m) y σ) (l.up (m:=m) a σ) (l.row_jerk (m:=m) x σ)
    (l.row_jerk (m:=m) y σ) (l.down (m:=m) a σ)).eq Read.nil (Shadow.weighted_end s e σ x y z)

end Inlet
