module

public import Tide.Weights

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
variable {F H U : bk} {F' H' : cz} {n : ℕ}
local notation "der" => (PowerSeries.derivative (R:=ps))
local notation "derZ" => (PowerSeries.derivative (R:=ℂ))
/-- For h=0 these are q/t and v. For h=1 they are the displaced normal
component of q and t times its derivative. The force column has already
been multiplied by t^(h+2). -/
structure Balance (h : ℕ) (Q W F : bk) : Prop where
  first (n : ℕ) : (↑(n+h):ps)*atₑ (n+1) Q + tick (atₑ (n+1) Q) =
    δ (atₑ n Q)-atₑ (n+1) W
  second (n : ℕ) : (↑(n+1+h):ps)*atₑ (n+1) W + tick (atₑ (n+1) W) =
    δ (atₑ n W)-atₑ n F

variable {Q W : bk} {h : ℕ}
structure Level (R : Graph) (c : ℝ) (Q W : bk) (n : ℕ) : Prop where
  pos : Ready R c (max (2*n-3) 0) (atₑ n Q)
  vel : Ready R c (max (2*n-1) 0) (atₑ n W)
  dx : Ready R c (max (2*n-1) 0) (δ (atₑ n Q))
  dv : Ready R c (2*n+1) (δ (atₑ n W))

lemma Balance.step (d : Route b z R) (hb : b≠0) (l : Balance h Q W F)
    (u : Level R c Q W n) (w : Through R c n 3 F) :
    Level R c Q W (n+1) := by
  have v := (u.dv.weaken (q:=3+2*n) (by omega)).sub d (w n le_rfl)
  rw [←l.second] at v
  obtain ⟨v₀,v₁⟩ := v.solve d hb _ (by omega) (by omega)
  have a := (u.dx.weaken (q:=1+2*n) (by omega)).sub d
    (v₀.weaken (q:=1+2*n) (by omega))
  rw [←l.first] at a
  obtain ⟨q₀,q₁⟩ := a.solve d hb _ (by omega) (by omega)
  exact ⟨q₀.weaken (by omega),v₀.weaken (by omega),
    q₁.weaken (by omega),v₁.weaken (by omega)⟩

lemma Level.through (l : ∀ j, j≤n → Level R c Q W j) : Through R c n 0 Q :=
  fun i j=>(l i j).pos.weaken (by omega)

lemma Level.velocity (l : ∀ j, Level R c Q W j)
    (w : Scaled R c 0 (atₑ 0 W) A) : Signal R c 0 W (zc A) := by
  intro i
  rw [PowerSeries.coeff_C]
  split
  · subst i
    simpa using w
  · exact (l i).vel.bump (by omega)

end Tide
