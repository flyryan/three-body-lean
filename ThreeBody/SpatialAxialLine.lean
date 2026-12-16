module

public import ThreeBody.SpatialAxialEvent

/-! # Every later collision on a certified line is informative -/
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
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)

open Ejection.Line (Inline)
open Burrau (pair moment)
open Shooting.Inclined (total)
variable {L T : ℝ}

lemma inline_moment (hx : Ejection.Line.flip x=x) (hy : Ejection.Line.flip y=y) :
    moment x y=0 := by
  rw [Ejection.Line.on_axis hx,Ejection.Line.on_axis hy]
  ext i
  fin_cases i <;> simp [moment,Ejection.Line.pt]

lemma inline_zero (M : Masses) (hp : Inline P) (hv : Inline V) : spinSquare M P V=0 := by
  have hi := inline_moment (axis_pair hp) (axis_pair hv)
  have ho := inline_moment (axis_offset hp M) (axis_offset hv M)
  rw [spinSquare,total]
  change ‖innerMass M • moment (pair P) (pair V) + _‖^2=0
  simp [hi,ho]

theorem line_event (H : MaximalFlight M P V D f)
    (hp : Inline P) (hv : Inline V) (hm : Axial.Allowed M)
    (hi : Endpoint.Border M (M.energyOf P V) L f T)
    (ht : T ∈ D) (hs : T < s) (hc : lengthAt f s=0) :
    ∃ d, AxialEvent M P V D f s d := by
  obtain ⟨hd,hl,he⟩ := after_border H hi ht hs hc
  obtain ⟨d,j⟩ := (Site.mk H.flight hd hc).sight
  refine ⟨d,j,axis_tide j H hp hv,hl.ne',hm,Or.inl (Or.inl ?_)⟩
  have hn : 0 < inertiaAt M f s := j.law.apart
  rw [inline_zero M hp hv,zero_add]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) he) hn) (by norm_num)

/-- The launch test is sufficient without knowing which collision will
be observed. No further information about the intervening orbit is used. -/
theorem line_eight (H : MaximalFlight M P V D f)
    (hp : Inline P) (hv : Inline V) (hm : Axial.Allowed M)
    (hi : Endpoint.Border M (M.energyOf P V) L f T)
    (ht : T ∈ D) (hs : T < s) (hc : lengthAt f s=0) :
    EightAlone M P V D f s := by
  obtain ⟨_,j⟩ := line_event H hp hv hm hi ht hs hc
  exact j.alone H

end ThreeBody.Space.Tidal.LongRange.Impact
