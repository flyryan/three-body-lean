module

public import ThreeBody.SpatialAllRowsFinite

/-! # A uniform finite test for entire size histories at binary collisions -/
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

lemma smooth_zero (h : AnalyticAt ℝ p 0) : Signal.SmoothAt p 0 := by
  have ha (m : ℕ) : AnalyticAt ℝ (iteratedDeriv m p) 0 := by
    induction m with
    | zero => simpa using h
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  intro m
  exact (ha m).eventually_analyticAt.mono (fun _ k => k.differentiableAt)

lemma branched_zero (h : AnalyticAt ℝ p 0) : Signal.Branched p 0 := by
  refine ⟨1,one_ne_zero,?_,?_⟩
  · simp
  simpa using h

lemma near_zero {v : ℝ → ℝ} (hp : AnalyticAt ℝ p 0) (hv : AnalyticAt ℝ v 0)
    (he : ∀ m, iteratedDeriv m p 0=iteratedDeriv m v 0) : p =ᶠ[𝓝 0] v :=
  Signal.from_jet (branched_zero hp) (branched_zero hv) (smooth_zero hp) (smooth_zero hv) he

theorem complete {x y : Trial t} (h : ∀ n, x.agrees y n) :
    Signal.SameRecord x.mass y.mass x.life y.life x.path y.path := by
  have hx := regular_launch x.valid
  have hy := regular_launch y.valid
  have he := near_zero (analytic_chart x.valid hx x.inside) (analytic_chart y.valid hy y.inside)
    (fun k => h k k le_rfl)
  apply Signal.from_samples x.valid y.valid hx hy ⟨x.inside,y.inside⟩
  apply Eventually.frequently
  rw [←cube_away t,Filter.eventually_map]
  exact he.filter_mono nhdsWithin_le_nhds

/-- One order works for every launch, every positive mass triple and
gravity constant, even when the observation is made at a collision.
Only one of the two candidates has to be known to collide. -/
def Controls (n : ℕ) : Prop :=
  ∀ {t : ℝ} (x y : Trial t), x.hit →
    (x.agrees y n ↔ Signal.SameRecord x.mass y.mass x.life y.life x.path y.path)

theorem bound : ∃ n, Controls n := by
  obtain ⟨n,hn⟩ := finite_prefix
  refine ⟨max 4 n,?_⟩
  intro t x y hx
  refine ⟨fun h => ?_,fun h => (chart_record h x.valid x.inside _).2⟩
  obtain ⟨i,j⟩ := encode hx
  obtain ⟨l,k⟩ := encode (h.hit (le_max_left _ _) hx)
  have he := (term_jet _ _ _ _ _).mp h
  have eq : record i=record l := hn i l fun m hm => (j.reads m).symm.trans
    ((he m (hm.trans (le_max_right _ _))).trans (k.reads m))
  apply complete
  intro r
  apply (term_jet _ _ _ _ _).mpr
  intro m _
  exact (j.reads m).trans ((congrFun eq m).trans (k.reads m).symm)

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
