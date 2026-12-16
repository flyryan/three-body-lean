module

public import ThreeBody.SpatialAnalyticWindowCube

/-! # A convergence bound in the cubic clock separates binary collisions -/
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


namespace Window
open scoped ENNReal NNReal
open Parameters
variable {a₀ : Params} {U₀ : Set Params} {C₀ : ℝ} {ρ : ℝ≥0}

lemma ordinary (H : MaximalFlight M P V D f) (hs : s∈D)
    (ha : AnalyticAt ℝ (inertiaAt M f) s) : Sundman.ordinary (f s) := by
  by_contra h
  obtain ⟨a,h⟩ := (hit_iff (M:=M)).mp h
  obtain ⟨N,_,_,_,hb,_⟩ := Impact.record H hs h
  have hc : ContinuousAt (sensor (inertiaAt M f)) s :=
    (ha.deriv.div_const (c:=(2:ℝ)) |>.deriv).continuousAt
  have ht := ((Impact.nearby s).pow 2).mul ((hc.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={s}ᶜ))).pow 3)
  rw [show (0:ℝ)^2=0 by norm_num,zero_mul] at ht
  exact (sig_pos N).ne' (tendsto_nhds_unique hb.residue ht)

lemma branched {q : ℝ → ℝ} (ha : AnalyticAt ℝ q t) : Signal.Branched q t := by
  refine ⟨1,one_ne_zero,by simp,?_⟩
  have hs : AnalyticAt ℝ (fun u : ℝ => t+u^1) 0 := analyticAt_const.add (analyticAt_id.pow 1)
  exact ha.comp_of_eq hs (by simp)

/-- From an upper bound on all Taylor coefficients in the cubic clock,
no other binary can occur closer in physical time than the cube of the
certified radius. Either side of the observation can be used. -/
theorem isolation (H : MaximalFlight M P V D f) (ht : t∈D)
    (hb : Bounded (term (chart (inertiaAt M f) t)) ρ C₀)
    (hs : s∈D) (hn : s≠t) (hr : |s-t|<(ρ:ℝ)^3) : Sundman.ordinary (f s) := by
  have ho := regular_launch H
  obtain ⟨q,he,ha⟩ := extend (analytic_chart H ho ht) hb
  have he' : inertiaAt M f =ᶠ[𝓝 t] q ∘ back t := by
    rw [←cube_map t,Filter.EventuallyEq,Filter.eventually_map]
    filter_upwards [he] with u hu
    change chart (inertiaAt M f) t u = q (back t (liftTime t u))
    rwa [back_at]
  let W := D ∩ Metric.ball t ((ρ:ℝ)^3)
  have hw : IsPreconnected W := by
    rw [show W=D ∩ Ioo (t-(ρ:ℝ)^3) (t+(ρ:ℝ)^3) by rw [←Real.ball_eq_Ioo]]
    exact (H.flight.interval.ordConnected.inter ordConnected_Ioo).isPreconnected
  have hp : 0<(ρ:ℝ)^3 := (abs_nonneg _).trans_lt hr
  have ha' : ∀ r ∈ W, r≠t → AnalyticAt ℝ (q ∘ back t) r := by
    intro r h h'
    have hm : |r-t| < (ρ:ℝ)^3 := by simpa only [Metric.mem_ball,Real.dist_eq] using h.2
    exact (ha _ (radius hm)).comp (away h')
  have hu : ∀ r∈W, Signal.Branched (q ∘ back t) r := by
    intro r hx
    by_cases hn' : r=t
    · subst r
      obtain ⟨n,h₀,hm,hx⟩ := Signal.local_record H ho ht
      refine ⟨n,h₀,hm,hx.congr ?_⟩
      exact Filter.eventually_map.mp (Signal.translated hm t ▸ he' :
        inertiaAt M f =ᶠ[map (fun u : ℝ => t+u^n) (𝓝 0)] q ∘ back t)
    exact branched (ha' _ hx hn')
  have hs' : s∈W := ⟨hs,by rwa [Metric.mem_ball,Real.dist_eq]⟩
  have he'' := Signal.Branched.propagate hw (fun _ hx => Signal.local_record H ho hx.1)
    hu ⟨ht,Metric.mem_ball_self hp⟩ he' s hs'
  exact ordinary H hs ((ha' _ hs' hn).congr he''.symm)

end Window
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
