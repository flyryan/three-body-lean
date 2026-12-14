module

public import ThreeBody.SpaceNewtonRadixOrbit
public import ThreeBody.SpatialBurrauRobust

/-! # Couple the finite ledger to the all-time escape inequalities. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

open ThreeBody.Space.Burrau (Permanent ReachesBox)

theorem Ledger.forever (h : Ledger release Burrau.terminal) :
    ∃! F : ℝ → Triple3, Permanent Seven.initial 0 F :=
  ThreeBody.Space.Burrau.exact_release (fun H => h.exact H)

theorem Ledger.near (h : Ledger release Burrau.terminal) :
    ReachesBox (1/(2:ℚ)^1200) := by
  intro Q V D F H hb
  apply h.wide H
  have he : release = ThreeBody.Space.Burrau.starting (1/(2:ℚ)^1200) := by
    change ({Burrau.launch with eq := 2*1/(2:ℚ)^1200, ev := 2*1/(2:ℚ)^1200} : Box) = _
    rw [mul_div_assoc]
    rfl
  rwa [he]

theorem Ledger.spatial (h : Ledger release Burrau.terminal)
    (hp : Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Family.Box9 (1/2^1200) V 0) :
    ∃! F : ℝ → Triple3, Permanent Q V F := by
  apply ThreeBody.Space.Burrau.ReachesBox.permanent (ε:=1/(2:ℚ)^1200) (fun H hb => h.near H hb)
  constructor
  · push_cast
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (65536:ℝ) ≤ 2^16)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : (16:ℕ) ≤ 1200)))
  · push_cast
    exact hp
  push_cast
  exact hv

end Radix

end Newton

end ThreeBody.Space
