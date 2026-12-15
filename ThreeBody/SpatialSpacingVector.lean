module

public import ThreeBody.SpatialSpacingCubic

/-! # The leading tidal torque accumulated between successive physical minima -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

open Average (oscillation leading coefficient)
open BoundedPair (turn)
open RadialPhase (radial)
variable {W d : E} {F : Sweep p k} {e θ ω : ℝ}

lemma primitive_cycle (W d : E) (a θ : ℝ) (hw : 0 < ω) :
    Function.Periodic (fun t => oscillation a ω θ t • leading mass W d) (2*π/ω) :=
  fun t => by dsimp only; rw [oscillates a θ hw t]

lemma orbit_derivative (W d : E) (hl : 0 < l) (θ t : ℝ) :
    HasDerivAt (fun u => oscillation (2/l^2) (l^3/2) θ u • leading mass W d)
      (leading mass W (RadialPhase.radial 2 l θ t • d) - (-(2:ℝ)) • coefficient mass (2/l^2) W d) t := by
  rw [Average.quadratic,RadialPhase.radial,Average.coefficient_eq,smul_neg,neg_smul,neg_neg,
    smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,←sub_smul]
  exact (Average.oscillation_rate (2/l^2) θ t
    (show 0 < l^3/2 by positivity)).smul_const _

theorem vector_increment (h : Tilt.Chosen p k F.D F.f)
    (m : Average.Match p F.f e l θ W d) :
    let P := 2*π/(l^3/2)
    Tendsto (fun n => F.date n^3 • (BoundedPair.turn F.f (F.date (n+1)) - BoundedPair.turn F.f (F.date n)))
      atTop (𝓝 (P • ((-(2:ℝ)) • coefficient mass (2/l^2) W d))) := by
  intro P
  have hl := m.root
  obtain ⟨phase,T,C,g⟩ := m.phases
  have hd := calendar (F:=F) g
  have ht := Average.regular_tail F.trial.leg.law h.outcome
  have he := Average.expansion F.trial.leg.law h.outcome
    (RadialPhase.repeat_line (by norm_num : (0:ℝ)<2) hl m.orbit) m.tilt.speed
    (F.trial.leg.outer_ray m.tilt.outer)
  exact increment_limit F.increasing_time F.dates (by unfold P; positivity) hd m.law.spin
    ht he (orbit_derivative W d hl θ) (primitive_cycle _ _ _ _ (by positivity))

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
