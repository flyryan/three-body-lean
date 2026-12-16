module

public import ThreeBody.SpatialSweepRates

/-! # Opposite sign ranges for the third and fourth moment tests -/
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


namespace Sweep.Cell
variable {i j : Cell}

/-- On the nonnegative side of the second moment, the third moment
and its rate fix the field strength unless both pairs are balanced. -/
lemma high (ht : 0 ≤ i.second) (hw : i.turn≠0)
    (he : i.second=j.second) (hf : i.turn=j.turn)
    (hg : i.third=j.third) (hr : i.skew=j.skew) :
    i.A=j.A ∨ i.B=0 ∧ j.B=0 := by
  by_cases hs : i.skew=0
  · exact Or.inr ⟨i.balanced ht hw hs,
      j.balanced (he ▸ ht) (hf ▸ hw) (hr ▸ hs)⟩
  left
  have hb := j.odd
  rw [←he,←hf,←hg,←hr] at hb
  have ha := i.ha
  have hj := j.ha
  have hp : 0 < 8*i.A*j.A+20*(i.A+j.A)*i.second+5*i.second^2 := by positivity
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ hs
  apply mul_right_cancel₀ hp.ne'
  rw [zero_mul,zero_mul]
  linear_combination (2*j.A+5*i.second)*i.odd - (2*i.A+5*i.second)*hb

/-- On the nonpositive side, the fourth moment and its rate suffice. -/
lemma low (ht : i.second ≤ 0) (hw : i.turn≠0)
    (he : i.second=j.second) (hf : i.turn=j.turn)
    (hg : i.fourth=j.fourth) (hr : i.rate=j.rate) :
    i.A=j.A := by
  have hb := j.even
  rw [←he,←hf,←hg,←hr] at hb
  have ha := i.ha
  have hj := j.ha
  have hp : 0 < 4*i.A*j.A-14*(i.A+j.A)*i.second-5*i.second^2 := by
    nlinarith only [mul_pos ha hj,mul_nonpos_of_nonneg_of_nonpos ha.le ht,
      mul_nonpos_of_nonneg_of_nonpos hj.le ht,
      mul_nonpos_of_nonneg_of_nonpos (neg_le_iff_add_nonneg'.mp i.bound) ht]
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (i.detected ht hw)
  apply mul_right_cancel₀ hp.ne'
  rw [zero_mul,zero_mul]
  linear_combination (7*i.second-2*i.A)/14*hb - (7*i.second-2*j.A)/14*i.even

end Sweep.Cell

end ThreeBody.Space.Tidal.LongRange.Impact
