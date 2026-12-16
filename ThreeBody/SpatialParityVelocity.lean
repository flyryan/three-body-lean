module

public import ThreeBody.SpatialParityAxes

/-! # A second energy with the same six readings and nonzero transverse motion -/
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


namespace Parity
open Weighed
open Many (Units Realizes empty)
variable {X Y : Trial t} {j : Data} {m : ℕ} {K T₀ ε ρ z' y₀ : ℝ} {u₀ : Units M}



def side (u₀ : Units M) (ε z z' T : ℝ) :=
  Many.Units.slope z'*u₀.speed ε T-Many.Units.slope z*u₀.speed (-ε) T+
    (u₀.cost (-ε) z-u₀.cost ε z')/u₀.factor

def point (u₀ : Units M) (ε z y T : ℝ) := u₀.row ε (u₀.speed ε T) z y

structure Ready (u₀ : Units M) (ε z z' T y : ℝ) : Prop extends Axes u₀ ε z z' where
  nonzero : 0<y
  first : 0<u₀.speed (-ε) T
  second : 0<u₀.speed ε T
  energy₁ : 0<Lift.energy (point u₀ (-ε) z 0 T)
  energy₂ : 0<Lift.energy (point u₀ ε z' y T)
  agree : y^2=side u₀ ε z z' T
  gram : y^2<(1-z'^2)*u₀.speed ε T

lemma late (h : Axes u₀ ε z z') : ∀ᶠ T in atTop, ∃ y, Ready u₀ ε z z' T y := by
  have h₁ : 0<Many.Units.slope z'-Many.Units.slope z := by unfold Many.Units.slope; linarith only [h.gain]
  have h₂ : 0<1-z'^2-(Many.Units.slope z'-Many.Units.slope z) := by
    unfold Many.Units.slope
    linarith only [h.low,h.bound]
  let b := side u₀ ε z z' 0-(Many.Units.slope z'-Many.Units.slope z)*u₀.speed ε 0
  have hside (T) : side u₀ ε z z' T=(Many.Units.slope z'-Many.Units.slope z)*u₀.speed ε T+b := by
    unfold b side Units.speed
    ring
  have hv (a : ℝ) : Tendsto (u₀.speed a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [(hv ε).eventually (eventually_gt_atTop 0),
    (hv (-ε)).eventually (eventually_gt_atTop 0),
    (hv ε).eventually (eventually_gt_atTop (2*u₀.gravity-10*u₀.cusp*ε/9)),
    (hv (-ε)).eventually (eventually_gt_atTop (2*u₀.gravity+10*u₀.cusp*ε/9)),
    (hv ε).eventually (eventually_gt_atTop (-b/(Many.Units.slope z'-Many.Units.slope z))),
    (hv ε).eventually (eventually_gt_atTop (b/(1-z'^2-(Many.Units.slope z'-Many.Units.slope z))))]
    with T ht ht' he he' hx hy
  have hp : 0<side u₀ ε z z' T := by
    rw [hside]
    linarith only [(div_lt_iff₀ h₁).mp hx]
  refine ⟨Real.sqrt (side u₀ ε z z' T),h,by positivity,ht',ht,?_,?_,Real.sq_sqrt hp.le,?_⟩
  · simp only [energy,point,Units.row]
    linarith only [he']
  · simp only [energy,point,Units.row]
    linarith only [he]
  rw [Real.sq_sqrt hp.le,hside]
  linarith only [(div_lt_iff₀ h₂).mp hy]

lemma ready (u₀ : Units M) : ∃ ε z z' T y, Ready u₀ ε z z' T y := by
  obtain ⟨ε,z,z',h⟩ := axes u₀
  exact ⟨ε,z,z',(late h).exists⟩

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
