module

public import ThreeBody.SpatialEscapeForces

/-! # How the same potential prevents the pair from reaching the chosen size -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

def pairProduct (M : Masses) := M.G*M.m₂*M.m₃

lemma pair_pos (M : Masses) : 0 < pairProduct M :=
  mul_pos (mul_pos M.grav M.h₂) M.h₃

/-- Squared radial speed remaining after paying for all future inward pull. -/
def spare (M : Masses) (L R u : ℝ) :=
  u^2 - 2*Detection.gravity M*potential M R L

/-- A bound on the ordinary kinetic energy. Exactly the same potential
occurs here and in the integral of the force bound. -/
lemma Band.energy (hw : Band M L P) (he : M.energyOf P Z ≤ e) :
    Flyout.innerMass M * ‖pair Z‖^2/2 +
      outerMass M * spare M L (outerRadius M P) (Flyout.speed M P Z)/2 - e ≤
      pairProduct M / innerRadius P := by
  have hv : (Flyout.speed M P Z)^2 ≤ ‖Flyout.offset M Z‖^2 := by
    unfold Flyout.speed
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Early.projection _ (Flyout.offset M Z) hw.radius) 2
  rw [Masses.energyOf,Flyout.kinetic_identity] at he
  unfold spare pairProduct
  linarith only [hw.binding,he,mul_le_mul_of_nonneg_left hv (outer_pos M).le]

/-- No restrictions on the sign of the total energy or angular momentum. -/
structure Test (M : Masses) (e L r R u : ℝ) : Prop where
  inside : r < L
  outside : heavy M * L < R
  out : 0 < u
  fast : 0 < spare M L R u
  binding : e + pairProduct M/L < outerMass M * spare M L R u/2

def score (M : Masses) (L : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  spare M L (rho M f t) (radialSpeed M f t)

def Certificate (M : Masses) (e L : ℝ) (f : ℝ → Triple3) (T : ℝ) :=
  Test M e L (innerRadius (f T)) (rho M f T) (radialSpeed M f T)

lemma Band.cannot_reach (hw : Band M L (f t)) (ht : Physical M e f t) (hl : 0 < L)
    (he : e + pairProduct M/L < outerMass M * score M L f t/2) :
    innerRadius (f t) < L := by
  rcases hw.small.eq_or_lt with hi|hi
  · obtain ⟨hx,hy,_⟩ := ht.regular (hw.ordinary (hi.symm ▸ hl))
    have hd := (Flyout.offset_deriv M hy.hasDerivAt).deriv
    have hh : score M L f t = spare M L (outerRadius M (f t)) (Flyout.speed M (f t) (deriv f t)) := by
      unfold score radialSpeed jacobi
      rw [hd]
      rfl
    rw [hh] at he
    have hk := hw.energy hx.le
    rw [hi] at hk
    linarith only [hk,he,mul_nonneg (Flyout.inner_pos M).le (sq_nonneg ‖pair (deriv f t)‖)]
  exact hi

end Tidal.Endpoint

end ThreeBody.Space
