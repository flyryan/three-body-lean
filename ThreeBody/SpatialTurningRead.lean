module

public import ThreeBody.SpatialTurningBound
public import ThreeBody.SpatialAllRowsExample

/-! # Eight coefficients constrain the unknown strengths -/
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

open Turning
namespace Counts

variable {J : Coeff} {j : Data} {X Y Z : Trial t}

/-- Only eight coefficients are needed for a finite list of the
potential strengths and conserved quantities. -/
structure Reads (J : Coeff) (i : Data) : Prop where
  possible : Possible i
  size : J 0=i.I
  slope : J 3=2*i.I*i.p
  cusp : J 4=i.Λ
  speed : J 6=i.I*(i.V-i.g)+i.Λ*i.a
  square : J 8=i.Λ*i.a^2/28
  quadratic : J 10=i.c10
  cubic : J 12=i.c12
  quartic : J 14=i.c14

/-- At a fixed choice of the sign of the inner energy parameter,
the unknown scaled speed differs from the total strength by a known
constant. The cubic and quartic combinations are then affine. -/
def offset (J : Coeff) (a : ℝ) := (J 6-J 4*a)/(J 0)

def intercept (J : Coeff) (a : ℝ) :=
  66/5*(J 12/J 4-215*a^4/25872-a*Sweep.moment J a/11)

def gradient (J : Coeff) (a : ℝ) :=
  66/5*(J 0/(12*J 4))*(offset J a-3*Sweep.radial J^2)

def base (J : Coeff) (a : ℝ) :=
  2002/27*(J 14/J 4+1213*a^5/252252+2*a^2*Sweep.moment J a/637-
    90*a*intercept J a/1001)

def tilt (J : Coeff) (a : ℝ) :=
  -2002/27*(90*a*gradient J a/1001)

variable (h : Reads J i)
include h

lemma Reads.radial : Sweep.radial J=i.p := by
  have hi := h.possible.size
  rw [Sweep.radial,h.slope,h.size]
  field_simp

lemma Reads.offset : Counts.offset J i.a=i.V-i.g := by
  have hi := h.possible.size
  rw [Counts.offset,h.speed,h.cusp,h.size]
  field_simp
  ring

lemma Reads.moment : Sweep.moment J i.a=second i.h i.z := by
  have hc := h.possible.cusp
  rw [Sweep.moment,h.quadratic,Data.c10,h.cusp]
  field_simp
  ring

lemma Reads.oct :
    intercept J i.a + gradient J i.a*i.g = third i.h i.w i.z := by
  have hc := h.possible.cusp
  rw [intercept,gradient,h.offset,h.radial,h.moment,h.cubic,Data.c12,h.cusp,h.size]
  field_simp
  ring

lemma Reads.quad :
    base J i.a + tilt J i.a*i.g = fourth i.h i.w i.r i.z := by
  have hc := h.possible.cusp
  rw [base,tilt,h.moment,h.quartic,Data.c14,←h.oct,h.cusp]
  field_simp
  ring

lemma Reads.shift : 28*J 8/J 4 = i.a^2 := by
  have hc := h.possible.cusp
  rw [h.square,h.cusp]
  field_simp

end Counts
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
