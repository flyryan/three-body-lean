module

public import Shuttle.Skew

@[expose] public section
noncomputable section
namespace Shuttle
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {i j i' j' : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

variable {u b : Row Label ℝ} {x y z : V ℝ} {k a d : ℝ} {h : Profile}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}

variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}

variable (p : Wake.Deck m u b L x y z k a) (w : Warp m (site m u y) τ o)
include p w

variable {q' v' : ℝ→Row Label ℝ} {σ : Label→Label}
  (v₀ : Shadow.Duo m I q v q' v' u b (alter τ x o b))
include v₀

lemma vertical (f : ¬resolves m u L x) :
    Align (angle (b-alter τ x o b) y) (angle u x) 0 := by
  obtain ⟨r,j⟩ := horizontal p w
  obtain ⟨s,d⟩ := lateral p w v₀
  rcases eq_or_ne s 0 with rfl|n
  · exact d
  apply (f ?_).elim
  intro h a c
  apply hold p.hX p.hY p.base
  intro σ
  have e := (readings p v₀ (height p w) a c σ).1
  exact (mul_eq_zero.mp (read_angle j d e)).resolve_left n

lemma zero (f : ¬resolves m u L x) :
    Align (angle (b-alter τ x o b) x) (angle u y) 0 := by
  obtain ⟨r,j⟩ := horizontal p w
  have d := vertical p w v₀ f
  rcases eq_or_ne r 0 with rfl|n
  · exact j
  apply (f ?_).elim
  intro h v c
  have r : r*portionY a k h≠0 :=
    mul_ne_zero n (div_ne_zero (p.offset_ne v c) (sub_ne_zero.mpr p.distinct))
  apply hold p.hX p.hY p.base
  intro σ
  have e := (readings p v₀ (height p w) v c σ).2
  rw [Shadow.size,(skew p j d).read,tri_mul₁] at e
  exact (mul_eq_zero.mp e).resolve_left r

lemma nonaffine (f : ¬resolves m u L x) : Linked τ x o b :=
  identify p w (zero p w v₀ f) (vertical p w v₀ f)

end Shuttle
