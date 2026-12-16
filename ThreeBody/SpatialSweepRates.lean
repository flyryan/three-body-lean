module

public import ThreeBody.SpatialDoubleWitness
public import ThreeBody.SpaceFlyoutCoulombImpactRowRadial

/-! # Three moments and their angular changes -/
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
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Sweep
/-- Amplitudes for three consecutive terms in the field of the distant body.
The direction cosine has rate `v` when the collision ray is held fixed. -/
structure Cell where
  A : ℝ
  B : ℝ
  C : ℝ
  z : ℝ
  v : ℝ
  ha : 0 < A
  hc : 0 < C

namespace Cell

variable (i : Cell)

def second := i.A*(3*i.z^2-1)
def turn := i.A*i.z*i.v
def third := i.B*i.z*(5*i.z^2-3)
def skew := i.B*(5*i.z^2-1)*i.v
def fourth := i.C*(35*i.z^4-30*i.z^2+3)
def rate := i.C*i.z*(7*i.z^2-3)*i.v

lemma bound : -i.A ≤ i.second := by
  unfold second
  nlinarith only [mul_nonneg i.ha.le (sq_nonneg i.z)]

lemma odd :
    3*i.turn*(2*i.A+5*i.second)*i.third =
      (i.A+i.second)*(5*i.second-4*i.A)*i.skew := by
  unfold turn second third skew
  ring

lemma even :
    3*i.turn*(7*i.second-2*i.A)*i.fourth =
      (35*i.second^2-20*i.A*i.second-28*i.A^2)*i.rate := by
  unfold turn second fourth rate
  ring

lemma level (h : i.turn=0) : i.rate=0 := by
  rcases mul_eq_zero.mp h with hh|hh
  · simp [rate,(mul_eq_zero.mp hh).resolve_left i.ha.ne']
  simp [rate,hh]

lemma balanced (ht : 0 ≤ i.second) (hw : i.turn≠0) (hh : i.skew=0) : i.B=0 := by
  have hn := right_ne_zero_of_mul hw
  have hs := nonneg_of_mul_nonneg_right ht i.ha
  have hz : 0 < 5*i.z^2-1 := by linarith
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)).resolve_right hz.ne'

lemma detected (ht : i.second ≤ 0) (hw : i.turn≠0) : i.rate≠0 := by
  have hn := right_ne_zero_of_mul hw
  have hz := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hs := nonpos_of_mul_nonpos_right ht i.ha
  have he : 7*i.z^2-3 < 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero i.hc.ne' hz) he.ne) hn

end Cell
end Sweep

end ThreeBody.Space.Tidal.LongRange.Impact
