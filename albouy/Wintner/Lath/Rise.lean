module

public import Lath.Columns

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

lemma ordinary {T : Label→ℝ} (e : ∑ i,m i*T i=0) :
    Head (fun t=>proj m T z (q t)) (pc (proj m T z b)) := by
  have w (V : Label→ℝ) (j : ∑ i,m i*V i=0) := simple h (top u₀ j).1 (top u₀ j).2.1
  exact (p.orbit h g₀ (top u₀ e).1 (top u₀ e).2.1).lead
    (cancel (T:=band m T A₁ B₁ Z q) (A:=N₀) (entry_head h _ _) (entry_head h _ _)
      (entry_head h _ _) (w _ p.zeroX) (w _ p.zeroY) (w _ p.zeroZ) (by simp))

lemma drift :
    Drift B₀ N₀ R₀ S₀ (proj m A₁ y b) := by
  obtain ⟨i,_,w⟩ := positionY p
  obtain ⟨l,_,f⟩ := chargeY p u₀.deck
  obtain ⟨r,_,j⟩ := normal_facts p u₀
  have o := p.orbit h g₀ (top u₀ p.zeroX).1 (top u₀ p.zeroX).2.1
  have z₀ := p.orbit h g₀ (top u₀ p.zeroZ).1 (top u₀ p.zeroZ).2.1
  have b₀ := p.orbit h g₀ w f
  rw [r] at o
  rw [j] at z₀
  rw [show proj m Z y b=0 from p.lacks u₀.inside] at b₀
  exact ⟨⟨_,p.orbit h g₀ i l⟩,⟨_,b₀⟩,⟨_,o⟩,⟨_,z₀⟩,⟨_,entry_head h _ _⟩,⟨_,entry_head h _ _⟩,
    zero_column p u₀ h p.hX,⟨_,entry_head h _ _⟩⟩

lemma colZ :
    Head (fun t=>t*(N₀).x t) 0 ∧ Head (N₀).y 1 ∧ Head (fun t=>t*(N₀).z t) 0 := by
  have H := drift p u₀ h g₀
  obtain ⟨_,i⟩ := H.nx
  obtain ⟨_,j⟩ := H.nz
  obtain ⟨r,s,d⟩ := normal_facts p u₀
  have f : Head (N₀).x 0 := by simpa only [trace,r,map_zero] using ordinary p u₀ h g₀ p.zeroX
  have l : Head (N₀).y 1 := by simpa only [trace,s,map_one] using ordinary p u₀ h g₀ p.zeroY
  have t : Head (N₀).z 0 := by simpa only [trace,d,map_zero] using ordinary p u₀ h g₀ p.zeroZ
  exact ⟨Lath.next i (entry_head h _ _) (off u₀.deck u₀.warp h) (entry_head h _ _) f l t
    (by simp),l,Lath.next j (entry_head h _ _) (zero_column p u₀ h p.hY)
    (entry_head h _ _) f l t (by simp)⟩

end Lath
