module

public import ThreeBody.SpatialSplitUnit

/-! # Reversing the ray at a zero of the third moment -/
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


namespace Crossing

/-- At this angle the third moment vanishes, but its rate need not. -/
def cosine := √(3/5:ℝ)

lemma sq : cosine^2=3/5 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3/5)
lemma positive : 0<cosine := by unfold cosine; positivity
lemma cube : cosine^3=3/5*cosine := by rw [pow_succ,sq]

def side (M : Masses) (ℓ r a z u : ℝ) :=
  atUnit M ℓ z r (r*z+u) (r^2+1) a
def plus (M : Masses) (ℓ r a : ℝ) := side M ℓ r a cosine (1/2)
def minus (M : Masses) (ℓ r a : ℝ) := side M ℓ r a (-cosine) (-1/2)

theorem possible (M : Masses) (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) (r a : ℝ)
    (hz : z^2=3/5) (hu : u^2=1/4) :
    Possible (side M ℓ r a z u) := by
  apply unit_possible M hl hk
  · linarith
  · linarith
  rw [add_sub_cancel_left,add_sub_cancel_left,hz,hu]
  norm_num

lemma read12 (M : Masses) (ℓ r a : ℝ) :
    (plus M ℓ r a).c12=(minus M ℓ r a).c12 := by
  simp only [plus,minus,side,atUnit,Data.c12,second,third]
  ring_nf
  rw [cube]
  ring

lemma read14 (M : Masses) (ℓ r a : ℝ) :
    (plus M ℓ r a).c14=(minus M ℓ r a).c14 := by
  simp only [plus,minus,side,atUnit,Data.c14,second,third,fourth]
  ring_nf
  rw [cube]
  ring

lemma agree (M : Masses) (ℓ r a : ℝ) (hn : n≤14) :
    (plus M ℓ r a).coefficient n=(minus M ℓ r a).coefficient n := by
  interval_cases n <;> rw [Data.coefficient,Data.coefficient]
  all_goals first | rfl | exact read12 M ℓ r a | exact read14 M ℓ r a |
    (simp only [plus,minus,side,atUnit,Data.c10,second,Data.c13]; ring)

set_option maxHeartbeats 500000 in
lemma delta (M : Masses) (ℓ r a : ℝ) :
    (plus M ℓ r a).c15-(minus M ℓ r a).c15=
      2/7*(innerMass M*ℓ^2)*(M.G*M.m₁)*((left M-right M)*ℓ) := by
  simp only [plus,minus,side,atUnit,Data.c15]
  ring_nf
  rw [cube,sq]
  ring

lemma change (hd : M.m₂≠M.m₃) (hl : 0<ℓ) (r a : ℝ) :
    (plus M ℓ r a).coefficient 15 ≠ (minus M ℓ r a).coefficient 15 := by
  rw [Data.coefficient,Data.coefficient,←sub_ne_zero,delta]
  have he := mul_pos (inner_pos M) (pow_pos hl 2)
  have hs := mul_pos M.grav M.h₁
  exact mul_ne_zero (by positivity) (unequal_shift hd hl)

end Crossing
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
