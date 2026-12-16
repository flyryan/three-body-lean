module

public import ThreeBody.SpatialAnalyticSafetyRadius

/-! # Continuing the real power series up to either end of the physical orbit -/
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


namespace Safety
open scoped ENNReal NNReal
variable {ρ : ℝ≥0} {C₀ ε : ℝ}
  {j : FormalMultilinearSeries ℝ ℝ ℝ} {R₀ : ℝ≥0∞}

open Lift.Window (back liftTime back_at away)

theorem equality (H : MaximalFlight M P V D f) (ht : t∈D)
    (h : HasFPowerSeriesOnBall (chart (inertiaAt M f) t) j 0 R₀)
    (hb : Window.Bounded (term (chart (inertiaAt M f) t)) ρ C₀)
    (hr : 0<ρ) :
    EqOn (inertiaAt M f) (j.sum ∘ back t) (D ∩ disk t (ρ:ℝ)) := by
  have ho := regular_launch H
  have hj := j.hasFPowerSeriesOnBall (h.r_pos.trans_le h.r_le)
  have ha : inertiaAt M f =ᶠ[𝓝 t] j.sum ∘ back t := by
    rw [←cube_map t,Filter.EventuallyEq,Filter.eventually_map]
    filter_upwards [Metric.eball_mem_nhds (0:ℝ) h.r_pos] with u hu
    change chart (inertiaAt M f) t u = j.sum (back t (liftTime t u))
    rw [back_at]
    exact h.unique (hj.mono h.r_pos h.r_le) hu
  let W := D ∩ disk t (ρ:ℝ)
  have hw : IsPreconnected W :=
    (H.flight.interval.ordConnected.inter (disk_connected t (ρ:ℝ)).ordConnected).isPreconnected
  have hu : ∀ r∈W, Signal.Branched (j.sum ∘ back t) r := by
    intro r hx
    by_cases hn : r=t
    · subst r
      obtain ⟨n,h₀,hm,hx⟩ := Signal.local_record H ho ht
      refine ⟨n,h₀,hm,hx.congr ?_⟩
      exact Filter.eventually_map.mp (Signal.translated hm t ▸ ha :
        inertiaAt M f =ᶠ[map (fun u : ℝ => t+u^n) (𝓝 0)] j.sum ∘ back t)
    exact Window.branched
      ((hj.analyticAt_of_mem (inside h hb (disk_inside hx.2))).comp (away hn))
  intro y hy
  exact (Signal.Branched.propagate hw (fun _ hx => Signal.local_record H ho hx.1)
    hu ⟨ht,Metric.mem_ball_self (pow_pos (show 0<(ρ:ℝ) from hr) 3)⟩ ha y hy).eq_of_nhds

lemma majorant (H : MaximalFlight M P V D f) (ht : t∈D)
    (hb : Window.Bounded (term (chart (inertiaAt M f) t)) ρ C₀)
    (hr : 0<ρ) (hc : 0<C₀) (he : 0<ε) (hp : ε≤ inertiaAt M f t)
    (hs : s∈D) (hm : s∈disk t (reach ρ C₀ ε:ℝ)) : ε/2≤ inertiaAt M f s := by
  obtain ⟨j,R,h⟩ := analytic_chart H (regular_launch H) ht
  have hi := disk_inside hm
  have hl := reach_lt hr hc he
  have hw : s∈disk t (ρ:ℝ) :=
    Metric.ball_subset_ball (by gcongr;exact hl.2.le : (reach ρ C₀ ε:ℝ)^3≤(ρ:ℝ)^3) hm
  rw [equality H ht h hb hr (show s∈D ∩ disk t (ρ:ℝ) from ⟨hs,hw⟩)]
  exact floor h hb hr hc he (by simpa [chart] using hp) hi

end Safety
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
