module

public import ThreeBody.SpaceNewtonBurrauTerminal
public import ThreeBody.SpaceNewtonBurrauBounds

/-! # Checked finite segment of a Pythagorean triple from rest. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Burrau
open Search Enclosures
variable {L : Law} {δ γ d₀ : ℚ} {B₀ B₁ B₂ : Box} {g : Panel} {gs : List Panel}

theorem terminal_exit (h : Holds terminal F) : Exit (F 72) (deriv F 72) := by
  change ‖F ((72:ℚ):ℝ) - realize terminal.q‖ ≤ ((1/10000:ℚ):ℝ) ∧
    ‖deriv F ((72:ℚ):ℝ) - realize terminal.v‖ ≤ ((1/10000:ℚ):ℝ) at h
  rw [Rat.cast_ofNat] at h
  have p := q_box h.1
  have v := v_box h.2
  exact ⟨(pair_control p).1,(pair_control p).2,(outer_control p).1,
    outward p v,turning p v⟩

/-- This is conditional only on the physical solution and the finite Boolean calculation.
The universal quantifier includes the two ends and all real intermediate times. -/
theorem certified (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 0) D F)
    (ha : test gs = true) :
    (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Apart (F t) (1/2500)) ∧
    Exit (F 72) (deriv F 72) := by
  obtain ⟨hp,he⟩ := orbit H ha
  exact ⟨hp,terminal_exit he⟩

/-- Same margins with perturbed initial position and velocity. The outer vector
is measured relative to the fixed 4:5 center even for perturbed force constants. -/
theorem tube (H : MaximalFlight M Q V D F) (hn : Tight.Nearby model (7*noise) M)
    (hb : At launch D F) (ha : test gs = true) :
    (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Apart (F t) (1/2500)) ∧
    Exit (F 72) (deriv F 72) := by
  have he := accept_ok model_ok hn H hb ha (by change (0:ℚ) ≠ 72; norm_num)
  refine ⟨?_,terminal_exit he.1.close⟩
  have hh := he.2
  change ∀ t ∈ uIcc ((0:ℚ):ℝ) ((72:ℚ):ℝ), t ∈ D ∧ Apart (F t) ((1/2500:ℚ):ℝ) at hh
  simpa only [Rat.cast_zero,Rat.cast_ofNat,Rat.cast_div,Rat.cast_one,
    uIcc_of_le (by norm_num : (0:ℝ) ≤ 72)] using hh

end Burrau

end Newton

end ThreeBody.Space
