module

public import ThreeBody.SpatialLongMatchNext
public import ThreeBody.SpatialLongMatchBoundary

/-! # The two collision systems have opposite decisions at equality -/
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

open Program Program.ProofBox
variable {side : Bool} {x₀ : Point 11} {R₀ S₀ ℓ₀ : ℝ}
variable (j : Launch (datumA x₀) M R₀ ℓ t Q V D f)
    (l : Launch (datumB x₀) N S₀ ℓ₀ t P W F g)
include j l

lemma delta26 :
    term (chart (inertiaAt M f) t) 26-term (chart (inertiaAt N g) t) 26=nextGap x₀ := by
  rw [←read_half _ (inputA x₀) rfl rfl j (le_refl 26),
    ←read_half _ (inputB x₀) rfl rfl l (le_refl 26)]
  rfl

lemma leading_limit (h : Root side x₀) :
    Tendsto (fun s => (inertiaAt M f s-inertiaAt N g s)/(s-t)^8)
      (𝓝[≠] t) (𝓝 (terminal x₀)) := by
  have hp := analytic_chart j.run.maximal j.run.ordinary j.run.sight.here
  have hq := analytic_chart l.run.maximal l.run.ordinary l.run.sight.here
  have hc := (jet_flat hp hq).mp (h.match23 j l)
  have hh : Tendsto (fun u : ℝ => (chart (inertiaAt M f) t u -
      chart (inertiaAt N g) t u)/u^24) (𝓝[≠] 0)
      (𝓝 (term (fun u => chart (inertiaAt M f) t u-chart (inertiaAt N g) t u) 24)) :=
    jet_limit (n:=24) (hp.sub hq) (fun i hi => hc i (by omega))
  rw [term_sub hp hq,Root.delta24 j l] at hh
  rw [←cube_away t,tendsto_map'_iff]
  simpa only [Function.comp_def,add_sub_cancel_left,←pow_mul,chart] using hh

lemma actual (h : Root side x₀) (he : reached (10^15) (nextFloor side) (nextGap x₀)) :
    Boundary side (inertiaAt M f) (inertiaAt N g) t (terminal x₀) (share M) (share N) := by
  have hp := analytic_chart j.run.maximal j.run.ordinary j.run.sight.here
  have hq := analytic_chart l.run.maximal l.run.ordinary l.run.sight.here
  have hn : 0 < nextGap x₀ := by
    cases side <;> norm_num [reached,nextFloor] at he <;> linarith only [he]
  refine boundary (h.match23 j l).size (difference (h.mass_ranges j.units l.units))
    ?_ (leading_limit j l h) ?_
  · have hs := h.strict_gap
    split at hs <;> split <;> first | contradiction | linarith only [hs]
  apply from_above hn
  apply remainder hp hq (h.match23 j l) (Root.delta24 j l) _ (delta26 j l)
  rw [stationary_term rfl rfl j (by decide : 25%2=1),
    stationary_term rfl rfl l (by decide : 25%2=1)]

end Resolution

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
