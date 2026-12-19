module

public import Keel.Length

@[expose] public section
noncomputable section
namespace Keel
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

open Lath
variable {e : Slot}

variable (p : Frame m (site m u x) (site m u y) Z L)
variable (u₀ : Shuttle.Special m u b L x y z k a τ o)
include p u₀

local notation "P₀" => (Lath.trace m A₁ B₁ Z x q)
local notation "B₀" => (Lath.trace m A₁ B₁ Z y q)
local notation "N₀" => (Lath.trace m A₁ B₁ Z z q)
local notation "met" => (Loft.metric ((z ⬝ᵥ z)⁻¹) P₀ B₀ N₀)
local notation "xs" => (along u A₁)
local notation "ys" => (along u B₁)
local notation "zs" => (along u Z)

def turn (τ : Equiv.Perm Label) (e : Slot) : Slot := (τ e.1,τ e.2)

omit p u₀ in
lemma signed (D : Loft.Dot) (x y z t : ℝ) (o : Bool) :
    Loft.minus D x y z t=Loft.plus D (polarity o*x) (-polarity o*y) (polarity o*z) t := by
  cases o <;> simp [polarity,Loft.minus,Loft.plus]
  ring

lemma other (n : e.1≠e.2) (t : ℝ) :
    Loft.minus met (xs e) (ys e) (zs e) t =
    (base (atScale q t) (turn τ e) / base u e)^2 := by
  have h : base u (turn τ e) = base u e := mirror u₀.deck u₀.warp _ _
  have w := u₀.warp
  have f := w.even A₁ p.zeroX ((link_comm _ _ _).trans p.normal)
  have j := w.even Z p.zeroZ p.yz
  rw [←h,←length p u₀ (q:=q) (e:=turn τ e) (fun d=>n (τ.injective d)),signed _ _ _ _ _ o]
  simp only [along,h]
  simp only [turn,f,j,w.flip,←mul_sub,mul_div_assoc]

end Keel
