module

public import ThreeBody.SpatialSplitHigh

/-! # What the two launches have in common -/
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

namespace TurningRay
variable {r₀ : ℝ}

/-- The two records have prescribed size one and the same slope.
The component u determines their first discrepancy. -/
structure Witness (x y : Trial t) (r u a : ℝ) : Prop where
  fixed : x.life=univ ∧ y.life=univ
  time : 0<t
  early : ∀ s∈Ico 0 t, Sundman.ordinary (x.path s) ∧ Sundman.ordinary (y.path s)
  ratios : ratioOf y.mass<ratioOf x.mass
  value : x.size t=1
  slope : deriv x.size t=2*r
  positive : total x.mass x.start x.speed≠0
  vector : total x.mass x.start x.speed=total y.mass y.start y.speed
  signed : x.energy=5*L₀*a/9+(r^2+V₀ u)/2-B
  raw : Sweep.readings x.size t 17-Sweep.readings y.size t 17= -10017/218416*H*L₀*u
  split : SplitAt x y 16
  signal : r≠0 → a=0 → x.SignalTest ∧ y.SignalTest

lemma slope (j : Launch i M R ℓ t P V D f) :
    deriv j.trial.size t=2*i.I*i.p := by
  change deriv (inertiaAt M f) t=_
  have hh := j.run.sight.expansion
  rw [j.run.place,j.run.rate,radial,←mul_assoc,j.units.weight,dilationAt] at hh
  linarith only [hh]

lemma decisive (j : Launch i M R ℓ t P V D f) (hr : i.p≠0) (ha : i.a=0) :
    j.trial.SignalTest := by
  refine ⟨j.hit,?_,j.view,Or.inr ?_⟩
  · rw [Double.Trial.moving,slope j]
    exact mul_ne_zero (mul_ne_zero two_ne_zero j.allowed.size.ne') hr
  change innerMass M*instant M (M.energyOf P V) f t=0
  rw [j.run.total,j.inside,ha,mul_zero,zero_div]

lemma compare_ratios (j : ScaleFor (first r u a) M R ℓ)
    (l : ScaleFor (next r u a) N S k) : ratioOf N<ratioOf M := by
  have hj := j.ratio
  have hl := l.ratio
  simp only [first,next] at hj hl
  apply lt_of_mul_lt_mul_left _ H_zero.le
  linarith only [hj,hl,H_zero,mul_pos H_zero (ratio_pos N)]

end TurningRay
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
