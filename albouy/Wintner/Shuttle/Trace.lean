module

public import Shuttle.Pole
public import Shuttle.Shifts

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

variable {δ : Row Label ℝ} {σ : Label→Label}

lemma Align.read (e : Align X Y s) (σ : Label→Label) : cut σ X=s • cut σ Y := by
  funext i
  exact e _ _

lemma Align.act (e : Align X Y s) (m : Label→ℝ) (u : Row Label ℝ) (h : Profile) :
    rows m u h X=s • rows m u h Y := by
  funext i
  have t : Comb Y Y X s 0 := by
    intro i j
    rw [e i j,zero_mul,add_zero]
  simpa only [rows,zero_mul,add_zero,Pi.smul_apply,smul_eq_mul] using
    actOn_linear t (oneBin m u h) m u i

lemma read_angle (j : Align (angle δ x) (angle u y) r) (d : Align (angle δ y) (angle u x) s)
    (e : angleError σ m u δ x y h=0) :
    s*Sail.trace σ m u (angle u x) (angle u y) (angle u x) h=0 := by
  have t : Align (rows m u h (angle δ y)) (rows m u h (angle u x)) s := by
    intro i j
    rw [d.act,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_sub]
  rw [angleError,Sail.trace,Sail.trace,Sail.trace,j.read,d.read,t.read,tri_mul₂,tri_mul₃,tri_mul₁,
    diag3,diag3,mul_zero,mul_zero,zero_add,zero_sub,neg_eq_zero] at e
  exact e

end Shuttle
