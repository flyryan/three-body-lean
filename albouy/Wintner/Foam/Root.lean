module

public import Foam.Extract
public import Horizon.NormPair

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {z : ps} {a b : dp} {f g : ℝ → ℝ} {s t u v : ps}

open Four Tilt
open scoped Matrix
lemma Lifted.pow (l : Lifted z f a) (n : ℕ) : Lifted z (fun t=>f t^n) (a^n) := by
  induction n with
  | zero => simpa using Lifted.nat z 1
  | succ n ih => simpa only [pow_succ] using ih.mul l

def JetV (z : ps) (f : ℝ → V ℝ) (x : V dp) := ∀ i, Lifted z (fun t => f t i) (x i)

namespace JetV
variable {h k : ℝ → V ℝ} {x y : V dp}

lemma sub (l : JetV z h x) (m : JetV z k y) :
    JetV z (fun t=>h t-k t) (x-y) := fun i => (l i).sub (m i)

lemma dot (l : JetV z h x) (m : JetV z k y) :
    Lifted z (fun t=>h t ⬝ᵥ k t) (x ⬝ᵥ y) := by
  simp only [Matrix.vec3_dotProduct]
  exact (((l 0).mul (m 0)).add ((l 1).mul (m 1))).add ((l 2).mul (m 2))

lemma root {x y : V ps} (l : JetV z h (couple x y))
    (w : ∀ᶠ t in atTop,h t≠0) (p : Head (fun t=>(len (h t))⁻¹) s) (b : Stack s) :
    Lifted z (fun t=>(len (h t))⁻¹) (dual s (-s^3*(x ⬝ᵥ y))) := by
  obtain ⟨D,d⟩ := Layer.exists_layer p
  obtain ⟨g,o,e⟩ := (l.dot l).second
  have j : ∀ᶠ t in atTop,(len (h t))⁻¹*(len (h t))⁻¹ * (h t ⬝ᵥ h t) - 1=0 := by
    filter_upwards [w] with t ht
    have k := (len_pos ht).ne'
    rw [←len_sq]
    field_simp
    ring
  have t := (((d.mul d).mul o).sub (Layer.fixed 1)).congr (g:=fun _=>0) j
  have h₁ := t.top.unique (head_const 0)
  have h₂ := t.unique (Layer.fixed 0)
  simp only [couple_dot,couple_main,map_zero,map_one,dotProduct_comm y x,sub_zero] at h₁ h₂ e
  refine ⟨b,D,d,?_⟩
  change Echo z D (-s^3*(x ⬝ᵥ y))
  have n : (2:ps)≠0 := by
    intro k
    have m := congrArg PowerSeries.constantCoeff k
    rw [←one_add_one_eq_two,map_add,map_one,map_zero] at m
    norm_num at m
  have a : Stack (2:ps) := by rw [←one_add_one_eq_two]; exact qone.pack.add qone.pack
  apply Echo.unscale _ a n
  convert e.scale (b.pow 3).neg using 1
  · linear_combination s*h₂ - 2*D*h₁
  · ring

end JetV

end Foam
