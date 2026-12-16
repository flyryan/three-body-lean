module

public import ThreeBody.SpatialAnalyticSafetyExtension

/-! # A collision-free punctured interval even at zero angular momentum -/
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

/-- An absolute coefficient bound plus a positive lower bound on
the observed size certifies a time window on both sides. The guarantee
includes existence in the original maximal orbit. -/
theorem protect (H : MaximalFlight M P V D f) (ht : t∈D)
    (hb : Window.Bounded (term (chart (inertiaAt M f) t)) ρ C₀)
    (hr : 0<ρ) (hc : 0<C₀) (he : 0<ε) (hp : ε≤ inertiaAt M f t)
    (hs : |s-t|<(reach ρ C₀ ε:ℝ)^3) :
    s∈D ∧ ε/2≤ inertiaAt M f s ∧ (s≠t → Sundman.ordinary (f s)) := by
  have hl := reach_lt hr hc he
  let a := (reach ρ C₀ ε:ℝ)
  have ha : 0<a := hl.1
  have hi : disk t a ⊆ D := by
    apply (disk_connected t a).subset_of_closure_inter_subset H.flight.isOpen
      ⟨t,Metric.mem_ball_self (pow_pos ha 3),ht⟩
    rintro v ⟨hv,hu⟩
    by_contra hn
    have : NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.mp hv
    have hn' : ∀ᶠ u in 𝓝[D] v, ε/2≤ inertiaAt M f u := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hu)] with u hu h'
      exact majorant H ht hb hr hc he hp hu h'
    exact (by linarith : ¬ε/2≤0) (ge_of_tendsto (Signal.boundary_limit H hv hn) hn')
  have hm : s∈disk t a := by rwa [disk,Metric.mem_ball,Real.dist_eq]
  have hb' : a < (ρ:ℝ) := hl.2
  exact ⟨hi hm,majorant H ht hb hr hc he hp (hi hm) hm,
    fun hn => Window.isolation H ht hb (hi hm) hn
      (hs.trans (pow_lt_pow_left₀ hb' ha.le (by decide)))⟩

theorem neighborhood (X : Trial t) (hb : Window.Bounded (Parameters.signal X) ρ C₀)
    (hr : 0<ρ) (hc : 0<C₀) (he : 0<ε) (hp : ε≤X.size t)
    (hs : s<(reach ρ C₀ ε:ℝ)^3) :
    ∀ v∈Ico (t-s) t, v∈X.life ∧ Sundman.ordinary (X.path v) := by
  rintro v ⟨ha,hd⟩
  have hh : |v-t|<(reach ρ C₀ ε:ℝ)^3 := by
    rw [abs_of_neg (sub_neg.mpr hd)]
    linarith
  have h := protect X.valid X.inside hb hr hc he hp hh
  exact ⟨h.1,h.2.2 hd.ne⟩

end Safety
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
