module

public import Lath.Bottom

@[expose] public section
noncomputable section
namespace Lath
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

variable (p : Frame m (site m u x) (site m u y) Z L)
include p

variable (u₀ : Shuttle.Special m u b L x y z k a τ o)
include u₀

variable (h : Separate m I q v u) (g₀ : Gives m q u b)
include h g₀
local notation "P₀" => (trace m A₁ B₁ Z x q)
local notation "B₀" => (trace m A₁ B₁ Z y q)
local notation "N₀" => (trace m A₁ B₁ Z z q)
local notation "R₀" => (band m A₁ A₁ B₁ Z q)
local notation "S₀" => (band m Z A₁ B₁ Z q)
local notation "Y₀" => (band m B₁ A₁ B₁ Z q)

lemma colX (r : coeff m Z (angle b x)=1) :
    Head (fun t=>(P₀).x t/t) (ray a) ∧ Head (P₀).y (pc (proj m B₁ x b)) ∧
    Head (P₀).z 1 := by
  obtain ⟨i,j,w⟩ := positionX p
  obtain ⟨l,n,f⟩ := chargeX p u₀.deck
  have e : Head (fun t=>(P₀).x t/t) (ray a) := by
    simpa only [i,l,map_one,ray,trace] using scaled h A₁ x
  refine ⟨e,(p.orbit h g₀ j n).lead ?_,?_⟩
  · exact cancel (T:=Y₀) (A:=P₀) (yx p u₀ h) (entry_head h _ _) (entry_head h _ _)
      e (simple h j n) (simple h w f) (by simp)
  have t : Full ((S₀).act P₀) := cancel (T:=S₀) (A:=P₀)
    (zero_column p u₀ h p.hX) (entry_head h _ _) (entry_head h _ _)
    e (simple h j n) (simple h w f) (by simp)
  have v : proj m Z x b=1 := r
  simpa only [v,map_one,trace] using (p.orbit h g₀ w f).lead t

lemma colY :
    Head (B₀).x (pc (proj m A₁ y b)) ∧ Head (fun t=>(B₀).y t/t) (ray k) ∧
      Head (B₀).z 0 := by
  obtain ⟨i,j,w⟩ := positionY p
  obtain ⟨l,n,f⟩ := chargeY p u₀.deck
  have e : Head (fun t=>(B₀).y t/t) (ray k) := by
    simpa only [j,n,map_one,ray,trace] using scaled h B₁ y
  refine ⟨(p.orbit h g₀ i l).lead ?_,e,?_⟩
  · exact cancel (T:=R₀) (A:=B₀) (entry_head h _ _) (off u₀.deck u₀.warp h)
      (entry_head h _ _) (simple h i l) e (simple h w f) (by simp)
  have t : Full ((S₀).act B₀) := cancel (T:=S₀) (A:=B₀)
    (entry_head h _ _) (zero_column p u₀ h p.hY) (entry_head h _ _)
    (simple h i l) e (simple h w f) (by simp)
  have v : proj m Z y b=0 := p.lacks u₀.inside
  simpa only [v,map_zero,trace] using (p.orbit h g₀ w f).lead t

end Lath
