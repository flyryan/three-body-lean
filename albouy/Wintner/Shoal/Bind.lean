module

public import Shoal.Partition

@[expose] public section
noncomputable section
namespace Shoal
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
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
/-- The component of the first-layer limit beyond the physical intercept
    respects every homogeneous pairwise relation between the force columns. -/
lemma linked (d : Route α (denom h) R) (s : Separate m I q v u)
    (l : Chart q v Q W K) (o : Gives m q u b)
    (j : ∀ i k, Signal R c 0 (drop (Q i k)) (zc (J i k)))
    (v : ∀ i j,angle (Four.force m u) x i-angle (Four.force m u) x j=
      a*(angle u x i-angle u x j)) :
    Paired (angle u x) (tint (J-Inlet.embed b) x) m u := by
  intro i l' p q r e
  have z := fun i=>project_reply d s l o j i x
  exact ((z i).sub d (z l')).unique d (((z p).sub d (z q)).mul d r) (blend m u v i l' p q r e)

def Layered (m : ι→ℝ) (u : Row ι ℝ) (x y : V ℝ) (b : Row ι ℝ) (g h : Profile)
    (α : ℂ) (J : Row ι ℂ) : Prop :=
  Paired (angle u x) (tint (J-Inlet.embed b) x) m u ∧
  Paired (angle u y) (tint (J-Inlet.embed b) y) m u ∧
  ∀ (c : ℝ) (σ : Label→ι) (N : ℕ),
    tri (cut σ (Inlet.cast (angle u x))) (cut σ (Inlet.cast (angle u y)))
      (cut σ (sheet (moment m u g α (variation J m u h c) N) (Inlet.cast (angle u y))))=0

theorem layered (s : Separate m I q v u) (o : Gives m q u b) (t : ∀ᶠ t in atTop,leanOn (q t))
    (w : Deck m u b L x y z k a) (p : Centre g α) (i : BranchOK g) (j : Badge h) :
    ∃ J : Row ι ℂ, Layered m u x y b g h α J := by
  obtain ⟨Q,W,K,l⟩ := from_escape s
  have e : ∀ i,u i ⬝ᵥ z = u L.o ⬝ᵥ z := by
    intro i
    rw [←sub_eq_zero,←sub_dotProduct,w.flat]
  obtain ⟨C,D,n⟩ := from_normal s o e
  obtain ⟨R,d⟩ := Reef.route α (denominator j.valid) (nz j.valid)
  obtain ⟨A,a₁,_,r⟩ := special d p i
  obtain ⟨J,x₁⟩ := l.offset d p s j
  have same : variation J m u h 0=J := by simp [variation]
  have t₁ := x₁ 0
  rw [same] at t₁
  refine ⟨J, linked (a:=a) d s l o t₁ ?_,linked (a:=k) d s l o t₁ ?_,
    fun c σ N=>readout p a₁ (l.trace d p s o w e n t (x₁ c) (r c) σ) N⟩
  · intro i j
    simpa only [zero_mul,add_zero] using w.first i j
  intro i j
  simpa only [zero_mul,zero_add] using w.rate i j

end Shoal
