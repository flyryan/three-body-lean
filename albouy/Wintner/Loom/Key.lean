module

public import Loom.Action

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four Tilt Horizon
open Beam Finset Ridge Wake Sail
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {i j i' j' : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

variable {u b : Row Label ℝ} {x y z : V ℝ} {k a d : ℝ} {h : Profile}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
variable (p : Wake.Deck m u b L x y z k a)
include p

lemma unit_mark (r : 0≤d) :
    Tack.mark A₁ B₁ d = N m u x y (angleTag a k d) := by
  funext i j
  rcases eq_or_ne i j with rfl|e
  · simp [Tack.mark,Tack.Edge,N]
  by_cases w : Tack.Edge A₁ B₁ d i j
  · rw [Tack.mark,N,ite_eq_left w,ite_eq_left (yes p w),span_id p]
    simp only [site,diff]
  simp only [Tack.mark,N,w,ite_false,mt (no p r e) w]

theorem key (q : Quiet m u y) (c : ¬L.Holds Z) (f : link m B₁ Z=0)
    (o : ∀ h∈bins m u,mixed h → L.Holds (flow m (N m u x y h) Z)) :
    Tack.Frame m B₁ := by
  apply derive (around p) (across p) (distinct_sites p) (inward p q) (fair p q) c f
  intro d r t
  have h := seen p r
  rw [unit_mark p t.le]
  refine ⟨?_,o _ h ((angle_mixed p.distinct).mpr t.ne')⟩
  obtain ⟨l,v⟩ := Linear.scalar (overall p q h) (sym _ _ _) p.mass
  refine ⟨(1-portionY a k (angleTag a k d))*l,?_⟩
  intro i
  rw [site,flow_level,N_x p,rows,v,mul_assoc]

end Loom
