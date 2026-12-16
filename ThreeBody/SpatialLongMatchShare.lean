module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxExact
public import ThreeBody.SpatialLongMatchNoise

/-! # The critical observational accuracy for two distinct mass triples -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Resolution
open Program.ProofBox

variable {side : Bool} {Q' V' : Triple3}

/-- Body one is the one outside the colliding pair. -/
def share (M : Masses) := M.m₁/M.total

theorem difference (h : Ranges side M N) : 499/1000 < |share M-share N| := by
  have ha : share M < 1/2 := (div_lt_iff₀ M.total_pos).mpr (by linarith only [h.upper])
  have hb : 999/1000 < share N := (lt_div_iff₀ N.total_pos).mpr (by linarith only [h.extreme])
  have hc := neg_le_abs (share M-share N)
  linarith

/-- The two physical examples have a precise critical measurement
accuracy. At coarser resolutions no estimator of the third mass
fraction can guarantee even 499/2000 absolute error. At finer ones
one sample suffices to recover it exactly among these two candidates. -/
theorem threshold (h : Ranges side M N) (j : Witness side M N Q V Q' V' f g t) :
    ∃ c, reached (10^15) (lastFloor side) c ∧
      (∀ κ : ℝ, |c| < 2*κ → ∀ᶠ δ in 𝓝[>] (0:ℝ),
        (∀ ε, Recover (inertiaAt M f) (inertiaAt N g) t δ κ (share M) (share N) ε ↔
          |share M-share N| ≤ 2*ε) ∧
        ¬Recover (inertiaAt M f) (inertiaAt N g) t δ κ (share M) (share N) (499/2000)) ∧
      (∀ κ : ℝ, 0 ≤ κ → 2*κ < |c| → ∀ᶠ δ in 𝓝[>] (0:ℝ),
        ∃ guess : ℝ → ℝ, ∀ y,
          (Within (inertiaAt M f) y t δ κ → guess (y (t+δ))=share M) ∧
          (Within (inertiaAt N g) y t δ κ → guess (y (t+δ))=share N)) := by
  obtain ⟨c,hc,lim⟩ := j.observations.limit
  have he := j.one.size.trans j.two.size.symm
  obtain ⟨bad,good⟩ := sharp he lim (share M) (share N)
  refine ⟨c,hc,?_,good⟩
  intro κ hk
  filter_upwards [bad κ hk] with δ hδ
  refine ⟨hδ,fun h₀ => ?_⟩
  have h₁ := (hδ _).mp h₀
  linarith only [difference h,h₁]

end Resolution

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
