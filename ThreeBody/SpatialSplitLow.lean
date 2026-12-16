module

public import ThreeBody.SpatialSplitExist

/-! # Matching all transverse terms through order fifteen -/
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

lemma Z_cube : Z^3=7/25*Z := by rw [pow_succ,Z_sq]
lemma Z_four : Z^4=(7/25:ℝ)^2 := by rw [←Z_sq,←pow_mul]
lemma Z_six : Z^6=(7/25:ℝ)^3 := by rw [←Z_sq,←pow_mul]
lemma Z_eight : Z^8=(7/25:ℝ)^4 := by rw [←Z_sq,←pow_mul]
lemma W_cube : W₀^3=32485/47961*W₀ := by rw [pow_succ,W_sq]

lemma read10 (r u a : ℝ) : (first r u a).c10=(next r u a).c10 := by
  simp only [first,next,Data.c10,second,Z_sq]
  ring

lemma read12 (r u a : ℝ) : (first r u a).c12=(next r u a).c12 := by
  simp only [first,next,Data.c12,second,third]
  ring_nf
  rw [Z_four,Z_sq]
  ring

lemma read13 (r u a : ℝ) : (first r u a).c13=(next r u a).c13 := by
  simp only [first,next,Data.c13]
  ring_nf
  rw [Z_sq]
  ring

lemma read14 (r u a : ℝ) : (first r u a).c14=(next r u a).c14 := by
  simp only [first,next,Data.c14,second,third,fourth]
  ring_nf
  rw [Z_six,Z_four,Z_sq,W_sq]
  ring

lemma read15 (r u a : ℝ) : (first r u a).c15=(next r u a).c15 := by
  simp only [first,next,Data.c15]
  ring_nf
  rw [Z_four,Z_sq]
  ring

end TurningRay
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
