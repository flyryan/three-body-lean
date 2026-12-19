module

public import Sill.Additive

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
variable (d : Deck m u b L x y z k a)
include d

lemma uniform (q' : Quiet m u y) (t : Bands m u AX AY Z L) (c : ∑ i,m i*Z i=0)
    (o : link m Z AY=0) :
    Tones m u AX AY Z := by
  intro g p l r
  have h₀ (Q : ι→ι→ℝ) : diagonal Q (fun _ _=>1)=Q := by
    funext i j
    simp [diagonal]
  have u := close_band d (P:=fun _ _=>1) l c o
    (fun _ _=>rfl) (by simp only [h₀];exact t _ p l) (by
      rw [h₀,flow_level m _ UY,Loom.piece]
      exact (mixed_axial d q' p l).link_mul _ _ (around d).normal) r
  rwa [h₀] at u

lemma force_bands (s : Separate m I q v u) (o : Gives m q u b)
    (t : ∀ᶠ t in atTop,leanOn (q t)) (q' : Quiet m u y) (j : mixed h) (e : h∈bins m u) :
    Tones m u AX AY (rows m u h UX) := by
  have w := split_by_force d s o t q' j e
  have g₁ := dot_free d q' e j
  have c : ∑ i,m i * rows m u h UX i = 0 := by
    rw [←Loom.piece]
    exact Loom.balance (stripe_even _ _ _) _ _
  exact uniform d q' w c (by rw [link_comm,g₁])

end Sill
