module

public import ThreeBody.SpatialMassInputsRectangle

/-! # Certification on an entire rectangle of input ratios -/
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


namespace Prescribed
open Resolution Resolution.Locator

open ThreeBody.Space.RootSigns.Classify (order level level_ok order_ok)

/-- Correctness supplies exact program outputs over an infinite class of
inputs without reducing the Sturm sequence in the kernel for each example. -/
theorem box_output {a₀ b₀ : ℚ} (h : Box a₀ b₀) : shapeOrder a₀ b₀=18 := by
  have hp : 0≤(b₀:ℝ) := by linarith only [h.2.1]
  have ht : (b₀:ℝ)<1 := by linarith only [h.2.2]
  have hr : Real.sqrt b₀<1 := by nlinarith only [ht,Real.sq_sqrt hp]
  obtain ⟨M,_,_,_,_,he,hq,hz⟩ :=
    realize hp ht (by linarith only [hr,h.1.1] : (1+Real.sqrt b₀)/2 ≤ (a₀:ℝ)) one_pos
  have hw : ∀ n : ℕ, shapeOrder a₀ b₀≤n ↔ 18≤n :=
    fun n => (with_ratios (M:=M) (by rw [he,hq]) (by rw [he,hz]) n).symm.trans
      ((in_box h hq hz).iff n)
  exact le_antisymm ((hw _).mpr le_rfl) ((hw _).mp le_rfl)

theorem quadratic : shapeOrder 70 (1/31)=18 := by
  apply box_output
  norm_num [Box]

theorem integer : order 7000 41 59=18 := by
  let M : Masses := ⟨7000,41,59,1,by norm_num,by norm_num,by norm_num,one_pos⟩
  have hw : ∀ n : ℕ, order 7000 41 59≤n ↔ 18≤n := fun n =>
    (order_ok (M:=M) (a:=7000) (b:=41) (c:=59)
      (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) n).symm.trans
      (cutoff_eighteen _ one_pos n)
  exact le_antisymm ((hw _).mpr le_rfl) ((hw _).mp le_rfl)

end Prescribed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
