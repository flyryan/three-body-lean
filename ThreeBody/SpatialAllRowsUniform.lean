module

public import ThreeBody.SpatialAllRowsOrdinary

/-! # A common finite clock order at every regularized time -/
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

theorem ordinary_order {q : ℝ → ℝ} (hp : Signal.SmoothAt p t) (hq : Signal.SmoothAt q t)
    (ha : AnalyticAt ℝ (chart p t) 0) (hb : AnalyticAt ℝ (chart q t) 0)
    (he : Jet (3*n) p t q t) :
    ∀ m≤n, iteratedDeriv m p t=iteratedDeriv m q t := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hh := Ordinary.quotient (n:=m) hp hq (fun l hl => ih l hl (hl.le.trans hm))
    have he' := (jet_flat ha hb).mp (he.mono (by omega : 3*m≤3*n))
    have hz := he'.little (ha.sub hb)
    have h₀ : Tendsto (fun u : ℝ => (p u-q u)/(u-t)^m) (𝓝[≠] t) (𝓝 0) := by
      rw [←cube_away t,tendsto_map'_iff]
      simpa only [Function.comp_def,add_sub_cancel_left,Pi.sub_apply,chart,pow_mul] using hz
    have hq' := tendsto_nhds_unique hh h₀
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hq').resolve_right (by positivity))

/-- Use exactly the same clock at every instant. Both the time and
the type of event are unrestricted. Neither motion needs to be known
to encounter a collision. -/
def Universal (n : ℕ) : Prop :=
  ∀ {t : ℝ} (x y : Trial t),
    x.agrees y n ↔ Signal.SameRecord x.mass y.mass x.life y.life x.path y.path

lemma Universal.contact (h : Universal n) : Controls n := fun x y _ => h x y

theorem universal : ∃ n, Universal n := by
  obtain ⟨n,hn⟩ := bound
  obtain ⟨m,hm⟩ := Signal.finite_record
  refine ⟨max n (3*m),?_⟩
  intro t x y
  refine ⟨fun h => ?_,fun h => (chart_record h x.valid x.inside _).2⟩
  by_cases hx : Sundman.ordinary (x.path t)
  · by_cases hy : Sundman.ordinary (y.path t)
    · have ho := regular_launch x.valid
      have hp := regular_launch y.valid
      apply (hm x.valid y.valid ho hp ⟨x.inside,y.inside⟩ hx hy).mp
      exact ordinary_order (Signal.smooth_record x.valid.flight x.inside hx)
        (Signal.smooth_record y.valid.flight y.inside hy)
        (analytic_chart x.valid ho x.inside) (analytic_chart y.valid hp y.inside)
        (h.mono (le_max_right _ _))
    have hh := (hn y x hy).mp (h.symm.mono (le_max_left _ _))
    exact False.elim (hy ((hh.encounters t y.inside).mpr hx))
  exact (hn x y hx).mp (h.mono (le_max_left _ _))

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
