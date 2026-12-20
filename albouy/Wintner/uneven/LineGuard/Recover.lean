module

public import LineGuard.Cramer
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

namespace Centrality

open Edges

variable {x y l a b c d : ℝ}

lemma regular (hx : 2 < x) (hy : x < y) :
    (form x y).den ≠ 0 ∧ (form x y).pf ≠ 0 := by
  have h : 0 < x-2 := by linarith
  have k : 0 < y-x := by linarith
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have h₀ : 1/(y-2)^2 < 1/(y-x)^2 := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  have h₁ : 1/x^2 < 1/(4:ℝ) := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    nlinarith
  have hy₂ : 0 < y-2 := by linarith
  have h₂ := mul_lt_mul h₁ h₀.le (by positivity) (by norm_num)
  unfold den pf form
  exact ⟨ne_of_gt (add_pos (sub_pos.mpr h₀) (by dsimp;positivity)),
    ne_of_gt (add_pos (sub_pos.mpr h₂) (by dsimp;positivity))⟩

theorem recover_all (s : Centrality x y l a b c d) :
    b=(form x y).B x y l a ∧ c=(form x y).C x y l a ∧ d=(form x y).D x y l a := by
  obtain ⟨h,g⟩ := regular s.first s.last
  apply Edges.recover _ _ _ _ _ _ _ _ (b/4+c/x^2+d/y^2) h g
  · dsimp [form];ring
  · dsimp [form];linear_combination s.row1
  · dsimp [form];linear_combination s.row2
  · dsimp [form];linear_combination s.row3

end Centrality

end LineGuard
