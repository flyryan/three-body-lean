module

public import ThreeBody.SpatialWeighedCoordinates

/-! # Smoothness of every observation on the open parameter region -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}
open MeasurementDimension
open Parameters (Sensor result query)
variable {r₀ : Prior} {m : ℕ} {F₀ : Sensor}
namespace Prior
variable {u₀ v₀ : Prior}

variable {x₀ y₀ : u₀.Point}

lemma smooth_read (u₀ : Prior) (k : ℕ) : ContDiff ℝ 1 (fun x => u₀.readX x k) := by
  unfold readX
  by_cases h : k < u₀.rows.length <;> simp only [h,↓reduceDIte] <;> fun_prop

lemma smooth_size (u₀ : Prior) (M : Masses) : ContDiff ℝ 1 (u₀.size M) :=
  contDiff_const.mul ((smooth_read u₀ 0).pow 2)

lemma smooth_speed (hx : 0<u₀.readX x₀ 0) :
    ContDiffAt ℝ 1 (u₀.speed M) x₀ := by
  unfold speed
  cases h : u₀.spin with
  | none =>
    exact (smooth_read u₀ 4).contDiffAt
  | some v =>
    exact contDiffAt_const.div ((smooth_size u₀ M).contDiffAt.pow 2)
      (pow_ne_zero _ (mul_pos (outer_pos M) (pow_pos hx 2)).ne')

lemma smooth_lateral (u₀ : Prior) : ContDiff ℝ 1 u₀.lateral := by
  unfold lateral
  by_cases h : u₀.spin=some 0
  · simp only [h,↓reduceIte]; exact contDiff_const
  simp only [h,↓reduceIte]; exact smooth_read u₀ 3

lemma open_region (M : Masses) (u₀ : Prior) : IsOpen (u₀.region M) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hr : 0<u₀.readX x 0 := hx.1
  have h₂ : (u₀.readX x 2)^2<1 := hx.2.1
  have ha := (smooth_read u₀ 0).continuous.continuousAt.eventually
    (lt_mem_nhds hr)
  have hb := ((smooth_read u₀ 2).pow 2).continuous.continuousAt.eventually
    (gt_mem_nhds h₂)
  rcases hx.2.2 with h|h
  · filter_upwards [ha,hb] with y hy hz
    exact ⟨hy,hz,Or.inl h⟩
  have hc : ContinuousAt (fun y => (u₀.lateral y)^2) x :=
    ((smooth_lateral u₀).pow 2).continuous.continuousAt
  have hd : ContinuousAt (fun y => (1-(u₀.readX y 2)^2)*u₀.speed M y) x :=
    (continuousAt_const.sub ((smooth_read u₀ 2).pow 2).continuous.continuousAt).mul
      (smooth_speed hr).continuousAt
  filter_upwards [ha,hb,hc.eventually_lt hd h] with y hy hz hh
  exact ⟨hy,hz,Or.inr hh⟩

lemma smooth_shape (hx : x₀∈u₀.region M) :
    ContDiffAt ℝ 1 (u₀.shape M ℓ) x₀ := by
  unfold shape
  cases h : u₀.energy with
  | none =>
    exact (smooth_read u₀ _).contDiffAt
  | some v =>
    have hi : ContDiffAt ℝ 1 (u₀.size M) x₀ := (smooth_size u₀ M).contDiffAt
    have hg : ContDiffAt ℝ 1
        (fun y => M.G*M.total/(u₀.readX y 0)^3) x₀ :=
      contDiffAt_const.div ((smooth_read u₀ 0).contDiffAt.pow 3) (pow_ne_zero _ hx.1.ne')
    have hv : ContDiffAt ℝ 1
        (fun y => (u₀.readX y 1)^2+u₀.speed M y) x₀ :=
      ((smooth_read u₀ 1).contDiffAt.pow 2).add (smooth_speed hx.1)
    exact (contDiffAt_const.mul ((contDiffAt_const.add (hi.mul hg)).sub
      ((hi.mul hv).div_const _))).div_const _

end Prior
end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
