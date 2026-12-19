module

public import Lath.Coplanar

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

lemma start (r : coeff m Z (angle b x)=1) (l : ∀ᶠ t in atTop, leanOn (q t)) :
    Start P₀ B₀ N₀ a k (proj m B₁ x b) (proj m A₁ y b) := by
  obtain ⟨i,j,e⟩ := colX p u₀ h g₀ r
  obtain ⟨d,f,s⟩ := colY p u₀ h g₀
  obtain ⟨t,b₀,o₀⟩ := colZ p u₀ h g₀
  refine ⟨i,j,e,d,f,s,t,b₀,o₀,?_⟩
  filter_upwards [l] with w k
  obtain ⟨n,a,v⟩ := k
  exact minor _ _ _ _ _ _ _ _ _ _ _ _ (somewhere u₀.deck n a)
    (coplanar u₀.deck v p.zeroX) (coplanar u₀.deck v p.zeroY)
    (coplanar u₀.deck v p.zeroZ)

end Lath

