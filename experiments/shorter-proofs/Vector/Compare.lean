module
public import Gram
public import ThreeBody.SpaceFlyoutCoulombImpactProgPhysical

/-! # Comparison at the original physical interface -/

@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Gram

open Burrau
open Ejection (jacobi)
open RadialPhase (instant)

variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3}
variable {e τ ℓ : ℝ} {d : E} {Q V : Triple3} {n N : ℕ}

theorem same {i : Data} (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ)
      (deriv (jacobi M f) τ) d=i) (hn : n≤N) :
    size (Program.input i) N n = Program.batch (Program.input i) N n :=
  (physical j hl H ho hi hn).trans (Program.physical j hl H ho hi hn).symm

theorem same_rational {q : Program.Input ℚ} (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (hi : snapshot M ℓ (instant M e f τ) (jacobi M f τ)
      (deriv (jacobi M f) τ) d=Program.decode q) (hn : n≤N) :
    size q N n = Program.batch q N n := by
  have castEq := (rational (q:=q) j hl H ho hi hn).trans
    (Program.rational j hl H ho hi hn).symm
  exact_mod_cast castEq

end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Gram
