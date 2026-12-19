module

public import Shuttle.Trace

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

lemma skew (p : Wake.Deck m u b L x y z k a) {δ : Row Label ℝ}
    (j : Align (angle δ x) (angle u y) r) (d : Align (angle δ y) (angle u x) 0) :
    Align (basket m u (Shadow.pivot u δ) h (angle u y))
      (rows m u h (angle u x)) (r*portionY a k h) := by
  have q : flow m (N m u x y h) (angle δ x)=r • flow m (N m u x y h) (angle u y) := by
    funext i
    simp only [flow,j _ _,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun _ _=>by ring)
  intro i l
  rw [Loom.measure p,Loom.measure p,d.act,zero_smul,q,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,Pi.zero_apply,Pi.zero_apply,N_y p,N_y p]
  ring

end Shuttle
