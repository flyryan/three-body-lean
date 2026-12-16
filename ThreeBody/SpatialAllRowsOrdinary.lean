module

public import ThreeBody.SpatialAllRowsConsistent

/-! # Agreement of ordinary derivatives from a small difference in physical time -/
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


open Program (input coefficient batch)
variable {J : ℕ → ℝ} {K : ℝ → ℝ → Prop}

namespace Ordinary
variable {q : ℝ → ℝ}

/-- Ordinary-time Peano remainder for a difference. Each individual
derivative only needs to be differentiable in some neighborhood. -/
lemma quotient (hp : Signal.SmoothAt p t) (hq : Signal.SmoothAt q t)
    (h : ∀ i<n, iteratedDeriv i p t=iteratedDeriv i q t) :
    Tendsto (fun u : ℝ => (p u-q u)/(u-t)^n) (𝓝[≠] t)
      (𝓝 ((iteratedDeriv n p t-iteratedDeriv n q t)/n.factorial)) := by
  induction n generalizing p q with
  | zero =>
    have hh := hp.first.self_of_nhds.continuousAt.sub hq.first.self_of_nhds.continuousAt
    simpa using! (hh.continuousWithinAt (s:={t}ᶜ)).tendsto
  | succ n ih =>
    have h₀ : p t=q t := by simpa using h 0 (Nat.zero_lt_succ n)
    have hd : ∀ᶠ u in 𝓝[≠] t, HasDerivAt (fun u => p u-q u) (deriv p u-deriv q u) u := by
      filter_upwards [hp.first.filter_mono nhdsWithin_le_nhds,
        hq.first.filter_mono nhdsWithin_le_nhds] with u hu hv
      exact hu.hasDerivAt.sub hv.hasDerivAt
    have hu : Tendsto (fun u : ℝ => u-t) (𝓝[≠] t) (𝓝 0) := by
      have hu : Tendsto (fun u : ℝ => u) (𝓝[≠] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using! hu.sub_const t
    have hm (u : ℝ) : HasDerivAt (fun v : ℝ => (v-t)^(n+1)) ((n+1:ℝ)*(u-t)^n) u := by
      simpa using! ((hasDerivAt_id' u).sub_const t).pow (n+1)
    apply HasDerivAt.lhopital_zero_nhdsNE hd (Eventually.of_forall hm)
    · filter_upwards [self_mem_nhdsWithin] with u hne
      exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr (show u≠t from hne)))
    · have hh := hp.first.self_of_nhds.continuousAt.sub hq.first.self_of_nhds.continuousAt
      simpa [h₀] using! (hh.continuousWithinAt (s:={t}ᶜ)).tendsto
    · simpa using hu.pow (n+1)
    have hl := ih hp.shift hq.shift (fun i hi => by
      rw [←iteratedDeriv_succ',←iteratedDeriv_succ']; exact h _ (by omega))
    rw [iteratedDeriv_succ',iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    convert! hl.div_const (n+1:ℝ) using 2
    all_goals
      simp only [div_eq_mul_inv,mul_inv]
      ring

end Ordinary

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
