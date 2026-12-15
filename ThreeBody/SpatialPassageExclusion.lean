module

public import ThreeBody.SpatialPassageBudget

/-! # Excluding each speed limit separately -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
/-- Late upper bounds on minus the specific energy of BC and on the norm
of the specific angular momentum of BC. -/
def Envelope (M : Masses) (f : ℝ → Triple3) (a b : ℝ) : Prop :=
  0 ≤ a ∧ ∀ᶠ t in atTop, -a ≤ specific M (f t) (deriv f t) ∧ ‖spin (f t) (deriv f t)‖ ≤ b

variable {X Y : ℝ → E} (g : Comparison M f X Y W T)
include g

lemma exclusion (he : ∀ᶠ t in atTop, M.energyOf (f t) (deriv f t) ≤ 0)
    (hu : Envelope M f a b) (hr : Reject M k a b) (hk : k ≠ 0) :
    ¬ fixedNorm Y W k := by
  intro hh
  have hv := (periods g.law.duration).eventually hu.2
  have ha := ge_of_tendsto (inner_limits g).1 (hv.mono fun _ h => h.1)
  have hb := le_of_tendsto (inner_limits g).2.norm (hv.mono fun _ h => h.2)
  exact cost_bound ha hb hu.1 (budget g he) (area_cost g hk hh 0) hr

theorem neither (he : ∀ᶠ t in atTop, M.energyOf (f t) (deriv f t) ≤ 0)
    (hu : Envelope M f a b) (hb : Reject M (right M) a b) (hc : Reject M (-left M) a b) :
    ¬ speedLimit f .AB ∧ ¬ speedLimit f .AC := by
  rw [speed_test g (right M) .AB (Flyout.first M),
    speed_test g (-left M) .AC (Flyout.second M)]
  exact ⟨exclusion g he hu hb (Flyout.right_pos M).ne',
    exclusion g he hu hc (neg_ne_zero.mpr (Flyout.left_pos M).ne')⟩

end Tidal.Passage

end ThreeBody.Space
