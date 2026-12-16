module

public import ThreeBody.SpatialSparseUpper
public import ThreeBody.SpatialDimensionAdaptive

/-! # A nine-dimensional open family of spatial contact records -/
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


namespace Parameters
open MeasurementDimension
open Lift.Sparse
abbrev Params := Fin 9 → ℝ
variable {a b : Params} {j : Data}

/-- Nine independent real parameters. The scaled size is written as
a product so the map is polynomial everywhere. The seventh input is
the strength of the third body, the eighth the pair scale, and the
ninth the signed mass split. -/
def data (x : Params) : Data :=
  let g := x 6+2*(x 7)^3/9
  let r := ((x 7)^2-(x 8)^2)/4
  ⟨x 0*x 6,x 0*g*r,x 1,x 2,x 3,x 4,x 5,g,x 6,x 8,r⟩

/-- A nonempty open patch. The colliding bodies have distinct masses,
the approach is oblique and the three directions span space. -/
def domain : Set Params := {x | 0<x 0 ∧ 0<x 1 ∧ x 1<1 ∧ 0<x 6 ∧ 0<x 8 ∧ x 8<x 7 ∧
    (x 2)^2<x 4 ∧ (x 3-x 2*x 1)^2<(1-(x 1)^2)*(x 4-(x 2)^2)}

theorem dimension : Module.finrank ℝ Params=9 := by
  rw [Module.finrank_pi,Fintype.card_fin]

theorem open_domain : IsOpen domain := by
  unfold domain
  simp only [Set.ofPred_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem inhabited : domain.Nonempty := by
  refine ⟨![1,1/2,1,0,2,1,1,2,1],?_⟩
  norm_num [domain,Matrix.cons_val]

lemma possible (h : a∈domain) : Possible (data a) := by
  obtain ⟨hu,hz,hz',hh,hw,hk,hv,ht⟩ := h
  have hp : 0<a 7 := hw.trans hk
  have hr : 0<((a 7)^2-(a 8)^2)/4 :=
    div_pos (sub_pos.mpr (pow_lt_pow_left₀ hk hw.le (by decide))) (by norm_num)
  have hg : 0<a 6+2*(a 7)^3/9 := by positivity
  refine ⟨mul_pos hu hh,mul_pos (mul_pos hu hg) hr,hh,
    lt_add_of_pos_right _ (by positivity : 0<2*(a 7)^3/9),?_,?_,?_,hv.le,ht.le⟩
  · simp only [data]
    ring
  · simp only [data]
    ring
  change (a 1)^2≤1
  nlinarith only [hz,hz']

lemma active (h : a∈domain) : (data a).p^2 < (data a).V :=
  h.2.2.2.2.2.2.1

end Parameters
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
